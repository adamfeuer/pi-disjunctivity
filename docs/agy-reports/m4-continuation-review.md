# M4 continued research review — 2026-11-26

This records internal research checkpoints after `050e025`, not M4 acceptance.
The user explicitly replaced Carbon with Codex subagents. No Carbon invocation
occurred in these research reviews. The exact unconditional V theorem is still
missing; all new universal arguments under review are paper mathematics.

## Initial intermediate review

Reviewer: `/root/persistence_review`. Baseline:
`050e025aa6d1b4f65fb268add815d388255abebc`. Exact scope: the initial new
`docs/m4-rational-forcing.md`; frozen diff SHA-256
`9d71c8aa74794a84eed735f30811fc4390331dbab7a3340187ccae4bffcfcc72`.
The full response, diff, scope, source extracts and caller receipts are in
`/tmp/pi-m4-rational-forcing-review-20261126/`; `review.md` retains the complete
returned review. The reviewer independently matched hashes and read both guides
in full, the relevant actual declarations, and supplied source passages.

The completed verdict found no defects and no remaining diagnostic questions.
The initially missing Lagarias 5.2–5.3 extracts were supplied and inspected
during the same review; this was evidence completion, not a failed review retry.

| Item | Disposition |
| --- | --- |
| I1: discharge H's nonrational-function premise explicitly | Applied: analyticity and the irrational special value at the rational point `1/16` contradict membership in `Q(z)`. The separate large-base threshold remains unverified. |
| I2: identify the exponential sum and avoid silently targeting normality | Applied: the exact prefix and normalized sum are displayed, including frequency 21 for the rational model; finite-frequency interval testing is distinguished from all-frequency equidistribution. |

The review accepted the diagnostic claims at paper-proof level, not as kernel
results. It distinguished worker/parent checker receipts from its own read-only
inspection. No reviewer build, probe, mutation, service or delegation occurred.
Source review used supplied parsed text, with rendering limits retained.

## Combined checkpoint review

Reviewer `/root/persistence_review` completed the full seven-path checkpoint
against the same baseline. Frozen diff SHA-256:
`4a2ee7c28a231ec0b1be13ee379e125568001601adb26e48c0fc7374f4472a83`.
The scope was this report, `docs/m4-rational-forcing.md`,
`docs/m4-fourier-windows.md`, `docs/m4-auxiliary-products.md`,
`docs/m4-handoff.md`, `docs/proof-blueprint.md`, and `docs/research-log.md`.
The packet `/tmp/pi-m4-continuation-review-20261126/` retains the diff, hashes,
source extracts, caller checks and complete returned response in `review.md`.

**Completed outcome:** no defects, additional improvements or remaining
diagnostic questions. I1 and I2 above were verified as resolved. The supplemental
B&C Corollary 4.9(i) excerpt closed a source-coverage detail during the same
review. No retry or incomplete response was accepted. Both guides were verified
against unchanged copies previously read in full.

The review checked the corrected-denominator quantifiers, PNT's fixed modulus,
the residual's nonzero leading coefficient and domination for both degree signs,
and the limited conclusion of the Fourier comparison. It also checked the
detector sign, logarithmic integral, height/content argument, resultant scaling,
and the loss of pi-specific information in the Bézout identity. All mathematical
and publication boundaries remain explicit. No substantive repair was needed.
Post-review additions are factual completion/validation receipts only.

Guide SHA-256 identities:

- `docs/code-reviews/lean-adversarial-review-prompt.md`:
  `798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c`.
- `docs/code-reviews/lean-proof-strategy-and-tooling-review.md`:
  `c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b`.

## Caller validation and limits

The parent inspected and reran all four exact-rational checkers cited in the
three assessments; all exited 0. The Dirichlet scratch specialization compiled
with only `propext`, `Classical.choice`, `Quot.sound`. None of the countermodel,
PNT-based denominator, residual-asymptotic or auxiliary-product arguments is
claimed as a new kernel theorem. Their universal reasoning is presented in the
assessments, separately from finite arithmetic sanity checks.

Baseline Lean `4.37.0-rc1`, `lake build` (7205 jobs), and `lake env lean Test.lean`
passed; production Lean, audits and pinned dependencies have not changed.
Offline process tests (38), documentation checking (74 tracked Markdown files),
working/staged whitespace and protected-source preservation checks passed.
The seven task-owned documentation paths were committed locally as
`052234d83834b898125f0a9f9223572975526576`
(`Record M4 arithmetic and auxiliary-method investigations`). Final staged
whitespace and documentation checks passed after factual review receipts were
added. Post-commit inspection verified the exact seven paths, unchanged
production/pin/audit scope, and preservation of unrelated work. The three
assessments retain distinct arguments and their necessary side conditions;
no unused proof API, tooling, or substantive simplification was found.

The follow-up factual receipt is identifiable by
`git log --all --oneline --grep='Record M4 continuation checkpoint receipt'`.
No push or PR was performed. This checkpoint does not end the ongoing research.

## Generating-function and phase checkpoint

The next review baseline is `7b73048c1671cb598d33f917ae8e04bcf3fbab46`.
Scope: `docs/m4-generating-functions.md`, the appended continuation in
`docs/research-log.md` and `docs/m4-handoff.md`, and this review record.
The mathematical assessment includes a scratch carry interface, natural-boundary
arguments, phase-correction sharpness, and the null-family averaging test.
Production Lean, pins, audits, the V contract and publication scope are unchanged.

Reviewer `/root/generating_review` completed the independent review of frozen
diff SHA-256 `a4f2723eaea0830709a3b344fdab9f4e0d7fef56ed94b81e487f18f59093115b`.
The exact packet and complete response are retained in
`/tmp/pi-m4-generating-review-20261126/`, with the response in `review.md`.
Both guides were read in full and their unchanged hashes verified. The reviewer
independently matched scope and scratch hashes, inspected the supplied primary
source passage and three worker reports, and reconstructed the mathematical
arguments. It performed read-only inspection, without builds, probes, mutations,
services or delegation. No Carbon was used.

**Completed D/I/Q outcome:** no defects, no nonblocking improvements requiring
a change, and no missing evidence blocking this diagnostic checkpoint. There
are no undisposed recommendations. The review explicitly retains the unresolved
V argument, the unformalized analytic/probability claims, caller-only execution
receipts and parsed-text source limitations. No repair or retry was required.

Caller validation passed: the five scratch carry declarations with the permitted
axioms, both exact arithmetic checkers, 38 offline process tests, the 75-file
documentation checker, working/staged whitespace, and unchanged production/pin/
audit scope. Production Lean was not rebuilt for these documentation-only
changes; the successful unchanged baseline and the separate scratch compilation
are distinguished. Post-review changes record these factual outcomes only.

The generating/phase checkpoint was committed locally as
`9b6ca1b63f21be4f57ff195a36effa09255384c0`. Post-commit inspection verified its
four documentation paths, unchanged protected sources and preserved unrelated
work. No unused API, tool change or substantive simplification was found.

## Logarithmic-constraint intermediate review

Reviewer `/root/generating_review` completed a separate intermediate review of
the initial `docs/m4-logarithmic-constraints.md`, baseline
`9b6ca1b63f21be4f57ff195a36effa09255384c0`, frozen diff SHA-256
`9fc35cf67dc5208d2f86836c1c343e72b864c3e375f686b23d2ab21e6e032819`.
The packet and complete response are retained in
`/tmp/pi-m4-logarithmic-initial-review-20261126/`, response `review.md`.
Both required guides were applied with their unchanged hashes above. The
reviewer independently reconstructed the four-/eight-pole kernel arguments and
the Bernoulli-dimension counterexample, and inspected supplied source images.

**D/I/Q outcome:** no defects or remaining diagnostic questions; one improvement:
I1 requested that the local exclusion of the zero polynomial be distinguished
from Breuillard–Varjú's implicit source convention. Applied in the source-contract
paragraph, after parent comparison with printed pp.2–3. The requested definition
pages were supplied during the same review, without a failed-review retry.
No recommendation was dropped or deferred. Combined checkpoint review remains
pending as the next mathematical investigations are integrated.

Execution remains caller evidence: the four-pole, eight-pole and Bernoulli exact
checkers were inspected and rerun successfully. External source theorems and
universal analytic arguments remain paper mathematics. The reviewer used only
read-only inspection, with no execution, mutations, services, Carbon or delegation.

## Arithmetic-cost combined review

Reviewer `/root/generating_review` completed the six-path review against
`9b6ca1b63f21be4f57ff195a36effa09255384c0`. The frozen diff SHA-256 is
`30649da07ee39234c3dabbf60d88e7080cf1eac45269bb5eac7e1cdaa91baee7`.
The packet `/tmp/pi-m4-arithmetic-cost-review-20261126/` retains `scope.json`,
`diff.patch`, source/report hashes, caller receipts and the full `review.md`.
Scope: the logarithmic and approximation assessments, Fourier extension,
research log, M4 handoff and this review record. Both required guides were
applied with the unchanged hashes recorded above.

The reviewer reconstructed the four-/eight-pole, polynomial interpolation,
holonomy, dihedral primitive-denominator, multibase and all-order tail
arguments and inspected relevant primary source images. It used read-only
inspection without executing checks, mutations, services, Carbon or delegation.

**Whole-cycle D/I/Q dispositions:** no defects or blocking questions. I1
verified the already applied source-notation clarification. I2 requested
explicit rational BBP recurrence samples and weights for the finite empirical
transform claim; applied, with the real/circle distinction retained. Parent
inspection of `Series.lean` and `Orbit.lean` confirms the rational-arithmetic
induction. I3 requested that the completed dihedral test leave the active
handoff list; applied. No recommendation was omitted or deferred.

The focused I2/I3 follow-up inspected exact two-path delta SHA-256
`941eae27dcb22f6aae3e1e0ec19294eb55504d0af726e7a61a3bee1b2ca690cd`,
retained as `clarification.patch`. Its full `clarification-review.md` resolves
both items with no new D/I/Q findings. This was a requested clarification
follow-up, not recovery from a failed review. Later edits record factual
review/check outcomes only.

Caller validation: all scoped exact arithmetic checkers passed, including
30 tail orders/245 anchor-order pairs and the dihedral degree-48 composition,
240-index valuation and 2,795 prime checks. The 38 offline process tests,
77-file documentation check and both whitespace checks passed. Production
Lean, audits and pins are unchanged from the successful baseline build and
Test.lean run; no production rebuild is claimed for documentation-only work.
External source theorems and universal analytic/arithmetic arguments remain
paper mathematics. This review does not certify V or complete M4. Subsequent
scratch-only inquiries lie outside this frozen checkpoint.

The reviewed six-path checkpoint was committed locally as
`b102ab3dde2820203e1c064f43f38f459a885a32`. Final staged diff SHA-256
`386d49172ca9f6968b3fc6d1a4bc3791b19d3368eb696639b296398e991eef92`
and final validation/post-commit receipts are retained in that packet.
Post-commit inspection found the exact owned paths, unchanged protected sources,
an empty index and preserved unrelated work; no unused infrastructure or
substantive simplification was found. Nothing was pushed and no PR was opened.

## Transform/period combined review

Reviewer `/root/generating_review` completed the four-path checkpoint review
against `b102ab3dde2820203e1c064f43f38f459a885a32`. The frozen diff SHA-256 is
`f6302c6eacc7c5dfd3c27a9b8a846ea97286076532a4751c731f78c634cd7566`.
The packet `/tmp/pi-m4-transforms-periods-review-20261126/` retains the exact
scope, diff, evidence manifest, caller receipts and complete `review.md`.
Scope: the new transform/period assessment, research log, M4 handoff and this
record. Both adversarial guides were applied with their unchanged hashes above.

The initial review covered the exact Borel coefficients/poles, avoiding model,
Stoneham–Wallis period and prefix bounds, full-three-phase replacement and
actual numerator, both Ramanujan normalizations and shifted period windows,
and Long's single-prime supercongruence with its first consumer. The reviewer
read all five reports/checkers, the earlier window erratum and primary source
images, and reconstructed the paper arguments.

**Whole-cycle D/I/Q dispositions:** one defect, D1, concerned the source's
strict discrepancy bound at open endpoints. The parent reproduced the q=81
counterexample and repaired the contract to use half-open intervals, explaining
why hexadecimal cells are unaffected. The original report was preserved with
a versioned correction and erratum. The focused follow-up resolves D1; neither
review identified other defects, nonblocking improvements or additional open
questions within the diagnostic scope. No recommendation was deferred.

The follow-up also reviews the subsequently added combined prime-window proof,
prime-endpoint precision, exact low-bit modulus and all-five-prefix construction.
Its exact three-path delta SHA-256 is
`93469c7ba62294f6cf3684e1d5dd36ad0918e0f13bd98b91a4a2db15a44fb00e`,
retained as `followup.patch` with `followup-scope.json` and the full
`followup-review.md`. It inspected the corrected/new reports, both new checker
sources, erratum, parent receipt and the supplied Sutherland PNT slide. No
findings remain. This was a substantive addition and requested repair follow-up,
not recovery from a failed review. Later edits record factual outcomes only.

Both passes were read-only: no builds, probes, checker execution, mutations,
services, Carbon or delegation. Successful checker executions remain caller
evidence. All six scoped arithmetic checkers and the endpoint check passed;
the combined-prime run includes 5,903 prime-window pairs and 244 prefix cases.
These finite checks and independent review do not certify universal source
results or substitute for kernel proofs. No production Lean, audit, dependency
or pin changed; the previously successful baseline build/Test.lean and 38
process tests apply to unchanged sources/tooling, with no new run claimed.
M4 and V remain incomplete. Subsequent recovery research lies outside this
checkpoint, and no Carbon, push or PR occurred.

Final caller validation passed the 78-file documentation check and both
unstaged/staged whitespace checks. Protected Lean sources, audits and pins
remain unchanged. The selected diff contains exactly the four reviewed paths;
unrelated Obsidian, notes and papers work is excluded.

That four-path checkpoint was committed locally as
`5b431a35e07427503e85f03c2a7ccdb33666863f`. Its final staged diff SHA-256 is
`8cab5b31c95f88a603e17e3916c86f38efe4603e13064d10a8d3081b82789713`.
The packet retains `final-validation.json` and `postcommit.json`: exact scope,
empty index after commit, unchanged protected sources and preserved unrelated
work. No unused infrastructure or substantive simplification was found.

## Positive-transform recovery review

Reviewer `/root/generating_review` completed the exact four-path review against
`5b431a35e07427503e85f03c2a7ccdb33666863f`. The frozen diff SHA-256 is
`cb3c6a50adea7f76b23aefab9383a85f4d09bf9c763079a120767a2a40d605f0`.
Packet `/tmp/pi-m4-catalan-review-20261126/` retains `diff.patch`, `scope.json`,
all evidence hashes and the full `review.md`. Scope: the new Catalan assessment,
research log, handoff and this record. Both required guides were applied with
unchanged hashes above, under the user-directed Codex replacement procedure.

**Whole-cycle D/I/Q dispositions:** no defects or additional open questions.
I1 requested updating the handoff's latest-continuation pointer; applied to
the positive-transform section. The reviewer explicitly classified this as
navigation only, needing no mathematical revalidation. No recommendation was
omitted or deferred. Subsequent changes record factual outcomes and the next
bounded discovery question, without altering reviewed mathematical claims.

Coverage included the exact finite block identity, primitive valuations,
strict enclosure and BBP margin consumer, arbitrary-order integrality and
both integer recurrences, uniform accuracy/height bound and diagonal benchmark.
The reviewer inspected the full worker report, both checker sources, parent
receipt and Guillera page, and distinguished the supplementary model from
the actual coefficient and pi enclosure. All evidence hashes matched.

Review was read-only, without builds, probes, checkers, services, mutations,
Carbon or delegation. Executions remain caller evidence: both exact checkers,
the 79-file documentation check and whitespace checks passed. Production Lean,
audits, dependencies and pins remain unchanged from the successful baseline;
no new build or kernel certification is claimed. These paper results do not
prove V or complete M4. The subsequent source-connection inquiry is outside
the mathematical scope of this checkpoint.

The positive-transform checkpoint was committed locally as
`1bb8bffc41a6f00f0047eaeb55dc66f2ff821b4d`. Final staged diff SHA-256
`da71f443cbf367e5c0e854712ea1467377825ea796b9802c3c5365dcb31f6b38`
and final validation/post-commit receipts are retained in the packet. The exact
four reviewed paths, empty index and unchanged protected sources were verified;
unrelated work remains preserved. No unused infrastructure or substantive
simplification was found, and nothing was pushed or published.

## Arbitrary finite-jet intermediate sketch review

Reviewer `/root/generating_review` independently reconstructed the immutable
parent report `/tmp/pi-m4-finite-jet-report-v1.md`, SHA-256
`5291b4e375954e793ddaf0c3f46586360d712a48c4790713fc98bae0ce76576f`,
against local baseline `1bb8bffc41a6f00f0047eaeb55dc66f2ff821b4d` before
integration. Scope comprised that report, the exact checker and its receipt;
the complete response is `/tmp/pi-m4-finite-jet-review-v1.md`. Both adversarial
guides and the argument-critic limits were applied, with unchanged guide hashes.

**D/I/Q outcome:** none. The reviewer checked the separate-for-each-K
quantifiers, positivity and jet-preserving cutoff, two rational moment
corrections, rational poles/complete monotonicity, beta-integral error bound
and actual recurrence indexing. It explicitly retained the loss of irrationality
and exact four-pole structure. Review was read-only without execution or
mutation; the successful finite checks remain caller evidence. The result is
approval of a paper sketch, not changed-file integration, a kernel proof or
M4 acceptance. Combined integration/source review remains pending.

## Finite-data combined review

Reviewer `/root/generating_review` completed the five-path review against
`1bb8bffc41a6f00f0047eaeb55dc66f2ff821b4d`, frozen diff SHA-256
`3522096da528bc766309ab519433c0edda766e77de1968cc035368c80f759d59`.
Scope: the rational-forcing assessment, proof plan, research log, handoff and
this record. Packet `/tmp/pi-m4-finite-data-review-20261126/` retains the exact
diff, manifest and full `review.md`. Both required guides were applied with
unchanged hashes above.

**Whole-cycle D/I/Q dispositions:** D1 identified a kernel-name collision in
the integrated finite-jet proof: P already denoted the null-series polynomial.
The parent repaired the section to recall and use the actual P_A throughout.
The reviewer inspected exact delta `symbol-repair.patch`, SHA-256
`0fa9eb749665a958255ef9a2824389cab7acf5169ee1870dfd59298df9a1af2c`,
during the same review and explicitly resolved D1. No other defects,
nonblocking improvements or additional open questions were found. Nothing
was omitted or deferred; this focused repair was not a failed-review retry.

Coverage included all five paths, both immutable reports/checker sources and
receipts, the source's actual theorem/coefficient/system/constant pages, every
specified rescaling, the Machin branch, and the all-B separating proof with
its fixed-cutoff limitation. The finite-jet integration retains its exact
quantifiers and missing irrationality. Subsequent edits record factual
review outcomes only; the active Pade test is outside this checkpoint.

All reviewer work was read-only inspection and mathematical reconstruction,
without checker execution, builds, probes, services, mutations, Carbon or
delegation. Parent exact checkers passed, including 33,792 rational-grid cases
and K=1,...,8 finite-jet constructions. The 79-file documentation and both
whitespace checks passed. Production Lean, audits and pins are unchanged;
no new build or universal kernel certification is claimed. M4 remains incomplete.

The finite-data checkpoint was committed locally as
`1dba613b5b9ba39143ca419db59b3a198be3c5a3`. Its final staged diff SHA-256 is
`c1a5f380315bb955e276c34837937a8e39063f5f6857da2cb4e80d82ba92d234`.
Final validation and post-commit receipts remain in the packet: exact five
paths, empty index, protected sources unchanged and unrelated work preserved.
No unused infrastructure or substantive simplification was found; no push or
PR occurred. The next residual investigation is outside that reviewed checkpoint.

## Digit-sensitive Pade review

Reviewer `/root/generating_review` completed the four-path review against
`1dba613b5b9ba39143ca419db59b3a198be3c5a3`, frozen diff SHA-256
`07c457288607d31609fa85dbf04d59005c1ba06cedba0c52f042323aa20dcff7`.
Scope: the new Pade assessment, research log, handoff and this record. Packet
`/tmp/pi-m4-pade-review-20261126/` retains the manifest, exact diff, caller
receipt and full `review.md`. Both required adversarial guides were applied
with unchanged hashes above, using the Codex replacement procedure.

**Whole-cycle D/I/Q dispositions:** no defects or additional open questions.
I1 requested explicit parameter domains in the general residual interface:
n integer, B positive integer, and q,m,L natural. Applied as requested; the
actual family already fixed B=1. No recommendation was omitted or deferred.
Other subsequent edits only record the review outcome.

Coverage included the exact residual identities, modulo-power-of-two
surjectivity, suffix indexing, height and remainder budgets, elementary
alpha-cost obstruction, primitive coefficient clearing and its distinction
from evaluated cancellation, positive determinant, inverse and exact
interpolation cost. The reviewer inspected the frozen report, full checker
source, immutable data and caller receipt, and source pp.11-12. All recorded
hashes matched. These are paper results and finite checks, not Lean proofs.

Review was read-only without execution, builds, probes, mutation, services,
Carbon or delegation. Exact-checker execution remains caller evidence. The
80-file documentation and whitespace checks passed before review; production
Lean, audits and pins are unchanged from the successful baseline. No new
kernel certification or M4 acceptance is claimed. The fresh signed-remainder
inquiry remains outside this checkpoint's mathematical scope.

The Pade checkpoint was committed locally as
`01ec415732a529930d32414ed153415171a0bfbc`. Final staged diff SHA-256
`7dd8f8d49abf20b3263c6e0549886b9b41596521600f564ba09b983bb3ff78e2`
and final-validation/post-commit receipts remain in its packet. The final
80-file documentation check passed using the permitted `/tmp` uv cache after
the default cache was inaccessible. Both whitespace checks passed. Exact paths,
empty index and unchanged protected sources were verified; unrelated work was
preserved. No unused infrastructure or substantive simplification was found.
Nothing was pushed or published.

## Signed-evaluation review

Reviewer `/root/generating_review` completed the five-path review against
`01ec415732a529930d32414ed153415171a0bfbc`, exact diff SHA-256
`bb156122e59eb312d64c3a07e5494aaf85e5d53e05b58c71000c6360fddeb8be`.
Scope: the new signed-evaluation assessment, proof plan, log, handoff and this
record. Packet `/tmp/pi-m4-signed-review-20261126/` retains its manifest,
full diff, caller receipt and complete `review.md`.

**Whole-cycle D/I/Q dispositions:** no items. The reviewer also confirmed the
prior Pade parameter-domain clarification and found no further substantive
simplification. Nothing was omitted or deferred. Subsequent changes only record
this completed outcome; the new 2-adic work remains outside the mathematical
scope of this checkpoint.

Coverage included all three full reports/checker sources and evidence hashes,
orthogonal-moment normalization and sign, rational derivative and image interval,
primitive rays/gcd factors, prime exclusions and evaluated denominator tradeoff,
and the periodic-gap argument with its precise weakened-certificate limitation.
Sutherland's PNT slide was visually rechecked. Both full adversarial guides
were retained and their unchanged hashes verified under the replacement procedure.

Review was read-only inspection and mathematical reconstruction, without
execution, edits, builds, probes, services, installations, Git mutations,
Carbon or delegation. Exact finite checks remain caller evidence, with no
universal certification inferred. The 81-file documentation and whitespace
checks passed before review. Production Lean, audits and pins remain unchanged;
V and M4 remain incomplete.

The signed-evaluation checkpoint was committed locally as
`d53f350bd786671c1ceb621593ccb86a21b37b26`. Final staged diff SHA-256
`b7316b7a0de83dd63ac79a06804f820e1cfc8fbfb5da6d3bd8642e81bf46389e`
and final-validation/post-commit receipts remain in its packet. The final
81-file documentation and both whitespace checks passed. Exact reviewed paths,
empty index and unchanged protected sources were verified, with unrelated work
preserved. No unused infrastructure or substantive simplification was found;
all commits remain local, with no push or PR.

## 2-adic invariant and models review

Reviewer `/root/generating_review` completed the six-path review against
`d53f350bd786671c1ceb621593ccb86a21b37b26`, frozen diff SHA-256
`e0179116f69afa1eb30527a6baa7376494bb4cf50915ed2823166ce698c94e0b`.
Scope: both new 2-adic assessments, proof plan, log, handoff and this record.
Packet `/tmp/pi-m4-two-adic-review-20261126/` retains the full diff, manifest,
caller evidence and complete `review.md`.

**Whole-cycle D/I/Q dispositions:** D1 identified an overbroad Newton-basis
vanishing statement. The parent repaired k<n to 0<=k<n, keeping the separate
root at -1. The reviewer inspected the exact one-line delta, SHA-256
`9f3476ab33f93d679dab7acb91f647196086a079558952fcac09e138ff989967`,
and explicitly resolved D1. The frozen original analytic report retains the
historical sentence and must be read with this correction. No other defects,
improvements or additional open questions were found. No item was omitted
or deferred; subsequent changes record factual outcomes only.

Coverage included all three full reports and checker sources, manifest hashes,
actual 2-adic analyticity and the convergent reflected-zero primitive, exact
prefix and reflected valuations, both distinct model constructions and their
real avoidance/height claims. Cohen's printed p.117 was visually inspected;
its role is confined to the final logarithm cancellation. Both full adversarial
guides and their unchanged hashes were retained under the replacement procedure.

Review was read-only without checker execution, builds, probes, edits, services,
installations, Git mutations, delegation or Carbon. The successful exact runs
remain caller evidence; finite cases do not prove the universal statements.
The 83-file documentation and whitespace checks passed before review. No Lean
export, changed trust assumption, visitation theorem or M4 acceptance is claimed.

The initial 2-adic checkpoint was committed locally as
`906eff1c527c145b9993f71eff49c08ff71b9b6a`. Final staged diff SHA-256
`e0964e728fb08e3a84cacafe0ad3cae62bd9f2c2464a52c805733a40e14dbbbd`
and final-validation/post-commit receipts remain in its packet. The final
83-file documentation and both whitespace checks passed; exact six paths,
empty index and unchanged protected sources were verified. Unrelated work
remains preserved. No unused infrastructure or substantive simplification
was found; no push or PR occurred.

## Forward-branch and all-jets extension review

Reviewer `/root/generating_review` completed the six-path extension review
against `906eff1c527c145b9993f71eff49c08ff71b9b6a`, frozen diff SHA-256
`487a757006b1625d9e4f33b46e4790d4086474b5a44b9e81738a6ffbbf027880`.
Scope: both 2-adic assessments, proof plan, log, handoff and this record.
Packet `/tmp/pi-m4-forward-review-20261126/` retains exact scope, full diff,
caller evidence and complete `review.md`.

**Whole-cycle D/I/Q dispositions:** no defects or additional open questions.
I1 clarified that 16^n*xi-E_n is the unscaled rounding target; I2 retained the
rational mesh denominators and real bounds needed for the height proof, beyond
the 2-adic valuation argument. The reviewer inspected the exact clarification
patch, SHA-256 `88d375e27afce14373bebd0c03b5d345b439608cfc6abfc0f64e1975f4f52d5d`,
and resolved both. I3 corrected two report-only phrases: exponential growth
concerns the product/conductor of fresh primes, not their count. The frozen
report remains preserved with `evidence-wording-erratum.md`, SHA-256
`529b259be25726a18ad337817c55e30d4ab42ea0689b39317c0f64f83219b168`.
The reviewer inspected and resolved I3. No item was omitted or deferred.

Coverage included both full reports and checker sources, all evidence hashes,
CRT and floor identities, fresh-prime factors/conductors, the actual negative
branch and its orientation limit, all-jets bounds and fixed-tie construction,
and the proof excluding eventual rational forcing and polynomial denominator
height. Both full adversarial guides and their unchanged hashes were retained;
the previous primary PNT inspection supports the fixed-modulus applications.

The review was read-only inspection and reconstruction, without execution,
edits, probes, builds, services, installations, Git mutations, delegation or
Carbon. Successful finite runs remain caller evidence. The 83-file documentation
and whitespace checks passed before review; no production Lean, audit or pin
changed. The forward visitation estimate and V/M4 remain open. Subsequent edits
only record this outcome; the new multi-anchor inquiry is outside this scope.

The forward-branch extension is committed locally as
`823844ed30fbf9ea738c830b7a6d5533e64cc4af`. Final staged diff SHA-256
`363419e376a8ebac1a38dfc727a2d44d9b2e9cc1c1d2c957c7bf8ca87ac2a2d2`
and final-validation/post-commit receipts remain in its packet. The final
83-file documentation and whitespace checks passed; exact scope, empty index
and unchanged protected sources were verified. Unrelated work was preserved;
no unused infrastructure or substantive simplification was found. No push or PR.

## Joint forward and prime-compression review

Reviewer `/root/generating_review` completed the six-path review against
`823844ed30fbf9ea738c830b7a6d5533e64cc4af`, frozen diff SHA-256
`8828dfc0d9d8165268987ea73a08d8eb12f7c2bac9ede0b7256b60211712329b`.
Scope: the two new arithmetic assessments, proof plan, research log, handoff
and this record. Packet `/tmp/pi-m4-prime-review-20261126/` retains scope,
full diff, caller evidence and the complete returned `review.md`.

**Whole-cycle D/I/Q dispositions:** no defects or additional open questions.
I1 corrected the handoff's latest-continuation pointer. The reviewer inspected
and resolved the one-line delta, SHA-256
`232e205cae3504b16948e44421821f6a3f4b3fe1cf1f97ecfb7cf082829a9dc0`.
No item was omitted or deferred. Subsequent edits record factual review outcomes.

Coverage included the full reports/checker sources, manifests and receipts,
exact endpoint compression, fixed-sign coefficients, the fixed-H limiting
argument, support and prime-power bounds, the actual p=19 cancellation, and
evaluated primitive divisibility with its restricted consumer. The forward
polynomial height/valuation argument, Hankel signs and carry-equation limit
were reconstructed. Sutherland's PNT page was visually checked; only fixed
modulus 4 is used. Both full adversarial guides were retained and their unchanged
hashes verified under the replacement procedure and argument-critic limits.

Review was read-only inspection and mathematical reconstruction; exact checker
executions, the 85-file documentation check and both whitespace checks are
caller evidence. No reviewer edits, builds, probes, execution, installations,
services, Git mutations, delegation or Carbon occurred. No production Lean,
audit or pin changed; no paper result is a Lean export or M4 acceptance.
The ongoing shared-tail and negative-branch tests are outside this frozen scope.

The forward arithmetic checkpoint is committed locally as
`1e079c1ac9adff4169d1506c87b5528968546468`. Final staged diff SHA-256
`85f9374a4051387fe824aaeabc66dd1d53050bd05d36136c6818e2da8edf9abc`
and final-validation/post-commit receipts remain in its packet. The final
85-file documentation and both whitespace checks passed; exact six paths,
empty index and unchanged protected sources were verified. Unrelated work
remains preserved; no unused infrastructure or substantive simplification
was found, and no push or PR occurred.

## Shared-tail and negative-branch extension review

Reviewer `/root/generating_review` completed the exact six-path review against
`1e079c1ac9adff4169d1506c87b5528968546468`, frozen diff SHA-256
`d78db395b99d00cf0ab6d506676dd082d17ff18dd95fe5ba833ce8414b20cbfc`.
Scope: the shared-residual assessment, prime-compression extension, proof plan,
log, handoff and this record. Packet `/tmp/pi-m4-shared-review-20261126/`
retains the complete diff, scope/evidence hashes, caller checks and verbatim
returned `review.md`. **Whole-cycle D/I/Q:** none; no item omitted or deferred.

The reviewer reconstructed safe interval costs, whole-prime-power partition,
prime selection, full dyadic/odd congruence, actual numerator dependence,
matrix inversion and height control, primitive reduction and gcd-one lattice
consumer. Pair moment dependence and fixed-order limits were checked without
extending their conclusions to full congruences or stronger analytic bounds.
The pair report v3 preserves v2 with only an ambiguity corrected: the allowed
point lies inside the hull, not the topological interior of the Cantor set.

Coverage also included the negative compression states and exact zero strip,
dyadic cancellation, support and fixed-H exponent argument, isolated modular
exception, and the model's adjusted mesh and denominator exponent. All three
reports and checker sources were read fully and their evidence hashes checked.
The pinned Bertrand theorem was inspected; the prior visually checked PNT
source and unchanged hashes were retained. Both full adversarial guides were
retained and verified under AGENTS, the replacement procedure and argument-critic
limits. No review recovery or substantive repair was needed.

Review was read-only mathematical reconstruction and inspection. Three checker
replays, the 86-file documentation check and both whitespace checks are caller
evidence. No reviewer checker/probe/build, edits, Git mutations, installation,
services, delegation or Carbon occurred. Subsequent edits record this outcome
only. No Lean export, universal computational certification or V acceptance
follows; the analytic discovery pass is outside this review scope.

The shared-tail checkpoint is committed locally as
`bea51f569ca53ee687c9106cd65395b3a54968a3`. Final staged diff SHA-256
`0aea98493a1fb4effce3d705d7561746c890b90b82510ad9e40eca5b5a8c4c25`
and final-validation/post-commit receipts remain in its packet. Final
86-file documentation and both whitespace checks passed; exact six paths,
empty index and unchanged protected sources were verified. Unrelated work was
preserved; no unused infrastructure or substantive simplification was found.
No push or PR occurred.

## Analytic sampling and complementary recurrence review

Reviewer `/root/generating_review` completed the exact five-path review against
`bea51f569ca53ee687c9106cd65395b3a54968a3`, frozen diff SHA-256
`4f3a133fb4fe12c67c3949f1ad862bdc0b2b200d7ed148d772c6d241a79ea4be`.
Scope: generating-function/entry extensions, proof plan, log, handoff and this
record. Packet `/tmp/pi-m4-sampling-review-20261126/` retains the full diff,
scope/evidence hashes, caller checks and complete returned `review.md`.
**Whole-cycle D/I/Q:** none; no item omitted or deferred.

Coverage included the contour and growth majorants, finite-alphabet hypotheses,
carry indexing and late tails, Newton transform, exact complementary recurrence,
and the finite entry construction. The reviewer reconstructed the denominator
sieve including open endpoints and nonzero perturbation, propagated congruences,
strict real bounds and loss of both zero-initialization conditions. Both reports
and checker sources, receipts, manifests and erratum were inspected with matching
hashes. Breuer--Simon source pages 12--13 were visually inspected. The `isqrt`
correction and later source-rendering evidence are accurately retained.

Both full adversarial guides and their unchanged hashes were retained under
AGENTS, the replacement procedure and argument-critic limits. Review was
read-only inspection and mathematical reconstruction. Exact checker executions,
the 86-file documentation check and both whitespace checks remain caller
evidence. No reviewer execution, probe, build, edit, Git mutation, installation,
service, delegation or Carbon occurred. Subsequent edits only record this
outcome; no substantive repair was needed. No new Lean export or V follows.
The Mellin/Poisson and conjugate-state investigations are outside this scope.

The sampling/entry checkpoint is committed locally as
`a1550277d0bb54bbb49b0377efb812297ee29a24`. Final staged diff SHA-256
`dd084e1a8bcd0e929b34d38c0b733e7bf4092e3dedbe24448f001bd6ce0724c7`
and final-validation/post-commit receipts remain in its packet. Final
86-file documentation and both whitespace checks passed; exact five paths,
empty index and unchanged protected sources were verified. Unrelated work was
preserved; no unused infrastructure or substantive simplification was found.
No push or PR occurred.

## Transform and conjugate-state review

Reviewer `/root/generating_review` completed the exact six-path review against
`a1550277d0bb54bbb49b0377efb812297ee29a24`, frozen diff SHA-256
`3c91e048b63d4bbf84c040236786d74f4698226aef7c8dd7bc9deb9c83eb9258`.
Scope: transform assessment, prime-compression extension, proof plan, log,
handoff and this record. Packet `/tmp/pi-m4-transform-review-20261126/`
retains full diff, scope/evidence hashes, caller checks and verbatim review.

**Whole-cycle dispositions:** D1 repaired the missing p-integral coefficient
hypothesis in generalized compression. The counterexample p=7,n=0,c_1=1/7
gives residues 1 versus 0. Production now restricts to the actual three dyadic
vectors; the preserved report has a domain erratum. The reviewer inspected and
resolved `domain-fix.patch`, SHA-256
`cd1325e614bfd2bc1e4861d5d98341f3f05f50ab74cd6f3e997b0288d9298534`,
and erratum SHA-256
`771d56e27b55bb8b776f1a043526f277d747cca2c4d835f508636bbac5b03f39`.
D2 repaired the minorant's integer domain to positive integers; negative m
can satisfy the ratio condition. The inspected patch SHA-256 is
`aaf98a335146ecd07cb70ad8dd6a94cd9e7d479dbc5c499d9211a3746265e1ba`.
I1 clarified the frozen Mellin report's coincident endpoint convention using
the inspected erratum SHA-256
`cc309de16ddde496ae42d790b21a2d03aca5930f4c146779ba76a919461b79f2`.
All three items are resolved; no open questions, omissions or deferrals remain
for these diagnostic claims. CANC and V stay open.

Coverage included both full reports/checkers, receipts/manifests, official
formula extracts and null-kernel context, with matching hashes. The reviewer
reconstructed strict minorant transfer, all contour residues and branches,
uniformity limits, theta normalization and dual length, null-prefix integral
and asymptotics, local transforms/endpoints/cofactors and paired-entry limits.
Both full adversarial guides and unchanged hashes were retained under AGENTS,
the replacement procedure and argument-critic limits.

Review was read-only inspection and mathematical reconstruction; checker runs,
the 87-file documentation check, whitespace checks and official HTML condition
inspection remain caller evidence. No reviewer executions, probes, builds,
edits, Git mutations, installations, services, delegation or Carbon occurred.
Subsequent edits record these outcomes only. No new Lean theorem or M4
acceptance follows. Sparse-completion and variable-telescoper research were
outside this exact scope.

The transform/conjugate checkpoint is committed locally as
`623d1bffa1a2991e16c0190eafdf338ef650eac2`. Final staged diff SHA-256
`af5234c92f1e4740e1423e843e1f87bd382e410c2efbc20a8f4c722de4ed4438`
and final-validation/post-commit receipts remain in its packet. Final
87-file documentation and both whitespace checks passed; exact six paths,
empty index and unchanged protected sources were verified. Unrelated work
was preserved; no unused infrastructure or substantive simplification was
found. No push or PR occurred.

## Gauge, sparse completion and antisymmetric-state review

Reviewer `/root/generating_review` completed the exact seven-path review against
`623d1bffa1a2991e16c0190eafdf338ef650eac2`, frozen diff SHA-256
`506ca8955200676f597255e691eaa581094e9ad6c40aafc66ba37f57fc94b162`.
Scope: rational-correction note, transform and prime-compression extensions,
proof plan, log, handoff and this record. Packet
`/tmp/pi-m4-gauge-review-20261126/` retains full diff, scope/evidence hashes,
caller checks and complete returned review. **Whole-cycle D/I/Q:** none;
no item omitted or deferred. Subsequent edits only record this outcome.

Coverage included all four full reports and checker sources, original/revised
root-checker difference, receipts/manifests and existing compression context,
with matching hashes. The reviewer visually inspected the irrationality source
at PDF pages 1 and 13. The preserved integer-square-root, degree-zero and
earlier endpoint clarifications are consistent. No substantive repair was needed.

The reviewer reconstructed Gauss normalization/character duality, aliases and
parity exceptions, approximation error and effective-modulus quantifiers;
the exact null-gauge construction, pole and tail claims, circular lifting,
occupation/content bounds, fixed-parameter survival and limit order; and the
antisymmetric kernel, CRT/sign/endpoint identities, Gauss information loss and
actual backward bound. All unresolved real-phase and uniform-shadowing premises
remain explicit; no all-method impossibility or V theorem is inferred.

Both full adversarial guides and unchanged hashes were retained under AGENTS,
the replacement procedure and argument-critic limits. Review was read-only
inspection and mathematical reconstruction. Checker runs, the 88-file
documentation check and whitespace checks remain caller evidence. No reviewer
execution, probe, build, edits, Git mutations, installations, services,
delegation or Carbon occurred. The ongoing p^2 lift is outside this scope;
no new Lean theorem or M4 acceptance follows.

The gauge/Gauss/antisymmetric checkpoint is committed locally as
`804138d0b5cde2cce5666eeb79bcef5642504946`. Final staged diff SHA-256
`4a6c3791b6c48e1e0e1527c934b7889d4bb3180684c58af8b133656302e35fbb`
and final-validation/post-commit receipts remain in its packet. Final
88-file documentation and both whitespace checks passed; exact seven paths,
empty index and unchanged protected sources were verified. Unrelated work
was preserved; no unused infrastructure or substantive simplification was
found. No push or PR occurred.

## Prime-square compression review

The separate `/root/generating_review` reviewer completed the exact five-path
review against `804138d0b5cde2cce5666eeb79bcef5642504946`: the new prime-square
assessment, proof plan, log, handoff and this record. The frozen diff hash is
`f92123b2e419271453672265ebe11592252d015336a81678eb17763819cdfd4d`.
The full returned review is `/tmp/pi-m4-square-review-20261126/review.md`,
SHA-256 `30244fa3684820ca774b7ab0274b3a7f01d653901c30c85ea6d4d7adb9adf64d`.
Both adversarial guides, their unchanged hashes, AGENTS, the replacement
procedure and argument-critic limits were retained. Inspection was read-only;
the reviewer ran no checker, probe or build and made no edits.

**Defects:** none. **Nonblocking improvements:** I1 requested an explicit
prime hypothesis at the opening definition of q2. It was implemented exactly;
the focused patch hash is
`635c03c387e0eaa2af13eb5b3c0aba609802ace32760ed5a0bc93f7fa102bfac`.
The reviewer verified the patch and working file and marked I1 resolved in
`focused-review.md` in the same packet. **Open questions/missing evidence:**
none blocking the stated paper results. The real-phase consumer remains open.

The reviewer reconstructed the unit domains in the quadratic algebra, both
finite-log pair identities, complete/partial root-filter normalization, exact
regular/pole cancellation, initialized exponents, prime-entry cofactor quotient,
precision counterexamples and endpoint dependence. The fixed-extra-digit sieve
was checked with its initialization limit. Parent independent derivation,
full evidence inspection and both exact checker replays passed; these execution
receipts and the 89-file documentation/whitespace checks remain caller evidence.
The original report, precision and normalization addenda and manifest chain
are retained. The complete-block congruence does not control the initialized
real phase. The E-function-zero connection is outside this review scope;
V and M4 remain open. No Lean export, audit, dependency, pin or trust change
is included. Final exact-diff, validation and post-commit receipts belong in
the same packet; publication is local only.

The resulting checkpoint is local commit `ccb24d0ef081bbcc7f7b5ff3a05cc97fa7853170`.
Its final patch hash is
`fa0943ce9794e466b0602144c934dba835865c4a182249175c8065e1963f28ce`.
The packet's final-validation and postcommit receipts verify the exact five
paths, empty index, unchanged protected files and preservation of unrelated
work. No unused infrastructure or substantive simplification was found.
No push or PR occurred.

## Initialized reconstruction and language-auxiliary review

The separate `/root/generating_review` reviewer completed the exact six-path review against
`ccb24d0ef081bbcc7f7b5ff3a05cc97fa7853170`: the prime-square reconstruction
extension, new language-auxiliary assessment, proof plan, log, handoff and
this record. Frozen diff SHA-256:
`362af10691eac625743a34a5ddcc7d0beb5c2f02a012d63595535155df61eac7`.
Full returned review: `/tmp/pi-m4-initialized-review-20261126/review.md`,
SHA-256 `a2e6c6d2ed6db2e0f2ce9dfffd05c4f539fbbc7692882558218b65d894ad694d`.
**Defects:** none. **Nonblocking improvements:** none requested.
**Open questions/missing evidence:** none blocking this checkpoint; V remains
unresolved. Both adversarial guides and their unchanged hashes were verified,
with AGENTS, the replacement procedure and argument-critic limits retained.
The reviewer used read-only file, hash and image inspection and mathematical
reconstruction; no checks were executed, files changed or services contacted.

Parent full reports/checkers, source theorem pages and manifests
were inspected; all three checker replays passed with matching receipts,
preserving frozen originals. The parent independently reconstructed the
valuation lattice and PNT costs, null-state discriminator, primitive content,
signed/simplex cancellations, resolvent poles and root-detector degree bound.
These are paper results, not Lean certificates or a visitation estimate.
The new CRT-consumer investigation is outside this review scope.

The reviewer specifically reconstructed the individual-factor lcm and prime
support, exact difference lattice, fixed-modulus PNT constants, strict interior
height/equality case, and null-state half-denominator cancellation. Language
coverage includes the product/content calculation, source argument domains,
tensor phase, simplex factorial and reflection, resolvent pole multiplicities,
and restricted cyclotomic claim. All scoped hashes matched; original and
adapted replay evidence was distinguished. The first missing V implication
remains escaping the avoidance set, which uniqueness does not prove.

The 90-file documentation and both whitespace checks passed as caller evidence.
Final exact-diff, validation and post-commit receipts are retained in the same
packet. No new Lean, audit, pin, dependency or trust change is included.
Publication remains local only.

## Exact CRT phase and unrestricted-lift review

Reviewer `/root/generating_review` completed the six-path checkpoint against
`213003555254a8f3ea8639533f397576814e7b3d`: the new CRT-phase assessment,
prime-square extension, proof plan, research log, handoff and this record.
Frozen diff SHA-256:
`f0976f003e10c1ffca9cbc384d428e7b688dc4b7908e9473a93fba310a87520b`.
The full returned review is
`/tmp/pi-m4-crt-lift-review-20261127/review.md`, SHA-256
`7120dc289d0bd1e30fbd3abf9d014f9ff26d68d6f02dd40271f4dec133bec395`.
**Defects:** none. **Nonblocking improvements:** none requested.
**Open questions/missing evidence:** none blocking this checkpoint; the
stronger precision and real estimate remain unproved. No recommendation was
omitted or deferred, and no substantive fix needed focused follow-up.

Caller evidence includes full reports/checkers, immutable manifests and
unchanged-copy replays for `/tmp/pi-m4-crt-word-20261126/` and
`/tmp/pi-m4-unrestricted-lift-20261127/`. Both replays exited 0 with identical
receipts and preserved original hashes. The parent reconstructed the CRT
inversion/carry/height and absolute-certificate arguments, and the divided
binomial, unrestricted cancellation, twisted tower and mixed-prime arguments.
The reviewer independently reconstructed these arguments, including all unit
domains, tower indexing, p=7 exception, signs, scaling, minorant quantifiers
and certificate-versus-actual-sum distinction. All scoped file and evidence
hashes matched. The actual null-state comparison preserves the missing
A-specific implication. No universal claim received a new kernel certificate.

AGENTS, the replacement procedure and argument-critic instructions were read;
both retained full adversarial guides had their unchanged hashes verified.
Review used read-only file inspection and mathematical reconstruction. Checker
executions, the 91-file documentation check and both whitespace checks remain
caller evidence. No reviewer build, probe, checker execution, file edit, Git
mutation, service contact or delegation occurred; Carbon remains disabled.
Later precision and real-consumer investigations were excluded. Final exact
diff, validation and post-commit receipts belong in the same packet. This
checkpoint remains local and does not accept V/M4 or end ongoing research.

## Boundary argument checkpoint and complete integration review

Reviewer `/root/generating_review` completed an intermediate argument review
against baseline `8a50efa27368f8052890b53fa7e06cc2b24716a5`. The exact 27-input
scope is `/tmp/pi-m4-boundary-argument-review-20261127/scope.json`; primary
report SHA-256 is
`eff6c0d8d1e09a86a19524df3ac98d4773f46f2e2ea4bc5cd0da0943c64a2c13`.
The full returned response is retained in that packet's `review.md`, SHA-256
`d58b24717e440a0d52734406086b1aa45441ac665004ecb00ba30d4d97bae24e`.
**Defects:** none. **Nonblocking improvements:** none requested.
**Open questions/missing evidence:** none blocking the argument checkpoint;
formalization and the real visitation estimate remain outstanding. No item
was omitted or deferred and no substantive repair was required.

The reviewer independently reconstructed the single-annulus principle, finite
horizontal-kernel stabilization, flat base change and natural subobject
transport. The Leibniz term disappears in the successive quotient, preserving
linearity of the kernel maps; whole-product injectivity was not substituted
for the required single-annulus conclusion. It checked Newton convergence,
deleted-disc domains, zero-normalized iterated primitives, comparison scalars,
the de Jeu convention, initialization, all-k quantifiers, tower gains and the
p=7 exception. Both full supporting reports/checkers, manifests, source text
and supplied page images were covered. All scoped hashes matched at review.
The earlier draft production note was context, not integration acceptance.

AGENTS, the reviewer replacement, argument-critic limits and both retained
full adversarial guides were applied with unchanged guide hashes verified.
The reviewer used only read-only inspection and mathematical reconstruction;
no checker, probe, build, extractor, service, Git mutation or delegation ran.
Executions remain caller evidence: analytic-inverse replay is byte-identical,
and the boundary-comparison receipt differs only in timestamp. Source review
and exact finite checks are not kernel certification.

The broader integration also includes the mixed-consumer barrier and three
positive-certificate packets. The parent read their full reports/checkers,
reconstructed their arguments, and replayed unchanged copies with matching
receipts and preserved originals. Same-session critic passes are retained:
the longer-determinant pass fixed the domain of its Q/p collision-height bound;
circle criticism retained the diagonal cost, singular-kernel limit and the
clustered-grid countertest. Their open actual-numerator questions remain open.
The intermediate verdict did not waive the separate integration review or
establish V/M4 acceptance.

Reviewer `/root/generating_review` then completed that seven-path integration
against the same baseline. Exact packet:
`/tmp/pi-m4-boundary-products-review-20261127/`; diff SHA-256
`1975ff0147550a42e65a1af71497091da4c28714d7659e83afc358997b83b71c`.
Full returned `review.md` SHA-256:
`1089d5f06b92ec0bdbe4c77ba55e77b7f27ebf83a7a81581254c45b34219422a`.
**Defects:** none. **Nonblocking improvements:** none requiring a scope change.
**Open questions/missing evidence:** no additional gap in the advertised paper
results; the actual V estimate is still missing. No recommendation was omitted,
deferred or treated as resolved by a finite check. No substantive fix required
focused follow-up.

The reviewer reconstructed all integrated inequalities and their domains,
checked all seven file hashes and 61 evidence hashes, read the four new full
supporting reports/checkers and available critics, and rechecked the boundary
integration against the earlier source inspection. Coverage includes canonical
floors, square-root uniformity, long-block collision costs, the singular
convolution and diagonal, parameter order, grid formulas and the exact missing
numerator inequality. Both adversarial guides were retained in full with
unchanged hashes verified. Read-only inspection and reconstruction were the
reviewer's only checks; no checker/build/probe/extractor, edit or service ran.

Caller documentation validation reports 93 tracked Markdown files, and both
whitespace checks exit 0. Final exact-diff, preservation and post-commit
receipts belong to the same packet. The newer precision-consumer, Bernoulli
energy and source-connection investigations are excluded. These reviews accept
the scoped paper assessment only; no new Lean proof, V/M4 acceptance, push or
PR is claimed, and ongoing research continues.

## Precision consumers and bounded energy integration — 2026-11-27 UTC

Baseline is local commit `dd4476039dc0aa0677a5dae14d8bc3bce79b6e47`.
The eight-path documentation scope consists of `m4-prime-defect-boundary.md`,
`m4-positive-certificates.md`, `m4-transform-phases.md`,
`m4-language-auxiliaries.md`, `proof-plan.md`, `research-log.md`,
`m4-handoff.md` and this record, all under `docs/` (this record under
`docs/agy-reports/`). No Lean, tooling, pin or unrelated workspace change
belongs to the scope. The user-directed Codex replacement remains in effect.

Five immutable packets supply the paper arguments: precision consumer,
balanced multiprime (manifest v2), Bernoulli consumer, short-sum sources and
fresh polygon phase, all dated `20261127` under `/tmp/pi-m4-*` as linked in
the respective mathematical notes. The parent read the complete reports,
checkers and separate critic passes, reconstructed their conclusions and
inspected primary source pages. Unchanged-copy replays for the four checkers
exited 0 and preserved originals. The precision and multiprime receipts match
apart from UTC; Bernoulli and polygon receipts are byte-identical. Source-only
claims have direct theorem/inequality inspection rather than numerical checks.
Documentation validation reports 93 tracked Markdown files; working whitespace
check exits 0. No new Lean verification is claimed for these paper results.

Reviewer `/root/generating_review` completed the independent review in
`/tmp/pi-m4-consumers-review-20261127/`. Frozen diff SHA-256 is
`cc22301a8cf820ba2cca06d291c162d64516696ec6ee0bfd96af8e7b552ccdcf`;
the full returned `review.md` has SHA-256
`c7d3573df44979b4e5101fde26e132ddafa0d6411a98edd695487eb3eb80d38e`.
**Defects:** none. **Nonblocking improvements:** none requiring a checkpoint
change. **Open questions/missing evidence:** no additional gap in the advertised
results; the actual canonical numerator estimate for V remains open.
No recommendation was omitted or deferred, and no substantive fix required
focused follow-up.

The reviewer reconstructed the primitive coefficient/carry costs, infinite
initialized pole subsequence, sharp energy bound, source parameter restrictions
and isolated-root height comparison. It read all five full reports, four
checkers, additional probe, critics and reassessment, and verified all eight
file hashes and 58 evidence hashes. At its request the caller rendered/extracted
Section 5, pages 10--11 of the frozen sliding-sum PDF, exit 0. The reviewer
inspected that supplement and verified its four hashes; the source contract
needed no correction. The source, command and hashes are retained in
`supplemental-source.json`. Both full adversarial guides and their unchanged
hashes were applied. Review consisted only of read-only inspection and
mathematical reconstruction; no checker, probe, build, extraction, edit, service
or delegation ran in the reviewer. All execution receipts are caller evidence.

Final validation and post-commit inspection are retained in the same packet.
Active positive-kernel and height work is outside this integration. This accepts
the scoped paper assessments, not a Lean theorem or M4. No remote publication
is authorized; research continues.

## Positive kernels, null height and pole classification — 2026-11-27 UTC

Baseline is local commit `c9f4fb7a310196a7f2dda949520883f86cf4a94f`.
The eight-path documentation scope is `m4-rational-forcing.md`,
`m4-prime-compression.md`, `m4-positive-certificates.md`,
`m4-logarithmic-constraints.md`, `proof-plan.md`, `research-log.md`,
`m4-handoff.md` and this record. No Lean, dependency, tool, pin or unrelated
workspace change is included. Carbon remains disabled by the user's override.

The frozen positive-kernel, adelic-height and rational-period-classification
packets under `/tmp/pi-m4-*-20261127/` retain the complete reports, checkers,
critic passes, source contracts and original manifests. Parent reconstruction
and unchanged-copy replays passed, preserving originals. Positive-kernel and
classification receipts differ only in UTC; the height receipt is identical.
The first positive replay harness expected a written receipt, while its checker
prints JSON. Corrected stdout capture and one repeat retained the child exit 0;
the failure and recovery are recorded, with no frozen checker modification.
The parent inspected Baker's original theorem page and Baker--Petsche v1
pages 9, 11, 13 and 14. The latter's unqualified Proposition 9 is not used;
the weighted Theorem 8 and exact kernel are the source inputs.

The classification manifest's input paths were hashed after concurrent draft
integration began. Exact committed copies under its `parent-source/` retain
the pre-existing eight-pole/Baker calculation and F model actually needed;
new draft conclusions are not inputs to themselves. The mathematical inputs
and this provenance distinction are explicit. The three same-session critics
are not independent review. Classification critic improvements I1--I3 were
applied before freezing: old versus new result, source-based status, and no
visitation claim. Its Q1--Q3 retain the missing word-to-rational-period bridge,
uncontrolled canonical floors and pending independent review respectively.

Reviewer `/root/generating_review` completed the required independent review
in `/tmp/pi-m4-positive-height-review-20261127/`. Frozen diff SHA-256 is
`15c8e40b0957736681a4f658536423b5f52da5b5e28f0f2a1f3c0977a3e64093`;
the full returned `review.md` has SHA-256
`c42c67440ad63457810e2b5560c06b1c17b4f7837e1aeddb3d9bfe3a48b07922`.
**Defects:** none. **Nonblocking improvements:** none requiring a checkpoint
change. **Open questions/missing evidence:** no additional gap in the advertised
results; the actual canonical phase/carry estimate remains absent. No finding
was omitted or deferred and no substantive repair required focused follow-up.

Both full adversarial guides were applied with unchanged hashes verified.
The reviewer reconstructed the sharp filter norm, uniform moment/Gram
comparisons, actual model carries, fixed-H prime survival, height normalization,
local field weight, Baker rational-value consequence and shifted-pole denominator
comparison. It read all three reports/checkers/critics/contracts and verified
all eight production and 60 evidence hashes. The pre-existing input copies
make the classification dependency noncircular.

At the reviewer's request the caller rendered/extracted Baker--Petsche pages
7--8, exit 0, supplying the positive archimedean discrepancy and Tate retraction.
The reviewer inspected the supplement and verified all four hashes, retained
with the command/source in `supplemental-source.json`. No contract correction
was needed. Review used only read-only inspection, hashing, receipt comparison
and mathematical reconstruction; no checker, probe, build, extraction, edit,
service or delegation ran. Execution receipts remain caller evidence.

Documentation and working/staged whitespace checks, exact scope, preservation
and post-commit necessity inspection are retained in the same packet. The newer
fractal Fourier and word-carry investigations are excluded. These paper reviews
do not establish a Lean theorem or V/M4 acceptance. Research continues.

## Forced propagation and uniform word-carry polynomials — 2026-11-27 UTC

Baseline is local commit `16f8735acd27bd0f0ebc774c0bdf012db4631536`.
The six-path documentation scope is `m4-crt-phase.md`,
`m4-language-auxiliaries.md`, `proof-plan.md`, `research-log.md`,
`m4-handoff.md` and this record. No Lean, dependency, tool, pin or unrelated
workspace change is included. The Codex replacement remains mandatory.

The frozen `/tmp/pi-m4-fractal-phase-20261127/` and
`/tmp/pi-m4-word-carry-20261127/` packets retain full reports, source/input
contracts, checker sources, critics, receipts and manifests. The parent read
and reconstructed them, visually inspected Dyatlov--Jin v3 pages 1, 2 and 4,
and replayed unchanged checker copies. Both child exits were 0; propagation
receipt is identical, word-carry differs only in UTC, and originals are
preserved. The Cantor strengthening was proposed by the parent, then
reconstructed by the worker; that is not independent acceptance review.
The worker's separate criticism applied I1--I3 before freezing: distinguish
the superseded finite-cell bound, retain the actual versus relaxed structure,
and label the synthetic terminal-tail checks correctly. The infinite
logarithmic integral remains a paper proof, not a numerical certificate.

Reviewer `/root/generating_review` completed the initial six-path review in
`/tmp/pi-m4-propagation-carry-review-20261127/`, against diff SHA-256
`09a753cabe0018e9d2acbd36a9869946cd122e847d3edec6db4527f7f0eca573`.
Its full `review-initial.md` has SHA-256
`31305f7400643036523702bce137f0d87c960685d1a3e0e8a5af2755a4ea75c8`.
It reconstructed the principal operator and Cantor arguments but found two
narrow defects and one nonblocking improvement:

- **D1, resolved by focused review:** Q now explicitly denotes the
  least common multiple of the entry and forcing reduced denominators.
  An arbitrary clearing multiple would not justify oddness or exponent 6.
- **D2, resolved by focused review:** the immutable word-carry
  `correction-v2.md` restricts the superseded finite-cell Chebyshev formula to
  d>=1 and gives the constant case separately. The main Cantor bound and
  checker domain are unchanged. `manifest-v2.json` preserves all original
  hashes and adds the supplement, SHA-256
  `e829f61331550aedd8a23233d0ad8f531d881f1967d410e9b6642387b73545ad`.
- **I1, resolved by focused review:** production explicitly declares
  b to be a positive integer clearing the rational polynomial coefficients.

No additional source or evidence gap was found. The actual numerator and
independently constrained Fourier-amplitude estimates remain unproved.
Both full guides were applied; all six file and 35 evidence hashes matched.
Review covered full reports/checkers/critics/contracts, source images and
checked Orbit/Tail interfaces through read-only inspection and reconstruction.
No checker, probe, build, extractor, edit, service or delegation ran in review;
execution receipts remain caller evidence.

The focused review inspected diff SHA-256
`40e9a66696f35f4e2aff87cf1e22c203981d90c71f44a08a0a63de285b8ee64f`,
all six current files, the correction supplement and its manifest, and all
35 original evidence hashes. Its full `review-followup.md` has SHA-256
`6a2cb3c9a24c461ef3e1d4503002881ca0d490b6b7959b58a9fec95727a8d423`.
Both defects and the improvement are resolved; there are no new findings or
unresolved review items. The principal operator and Cantor conclusions are
unchanged. The checker already restricts its Chebyshev section to positive
degree, so the prose correction requires no broader replay. Documentation,
whitespace, exact scope and preservation are checked by the caller before the
local checkpoint. The rational-entry investigation is excluded. No V/M4
acceptance is claimed; the parent continues authorized research.

## Rational-entry equivalence and fixed-family quantifiers — 2026-11-27 UTC

Baseline is local commit `c9a9c4646def554e5a5005534098fc496f6458dc`.
The five-path documentation scope is `m4-generating-functions.md`,
`proof-plan.md`, `research-log.md`, `m4-handoff.md` and this record. No Lean,
dependency, tool, pin or unrelated workspace change is included. The latest
handoff pointer is reconciled with its new dated section.

The frozen `/tmp/pi-m4-rational-entry-20261127/` packet retains the full report,
input contract, same-session critic, checker, receipts and manifest. The parent
read and reconstructed the circle omega-limit and finite-cover arguments,
fixed-family quantifiers and complete-grid identities; checked the actual
Orbit/Tail interfaces; and replayed an unchanged checker copy. Exit was 0,
all 5,369 checks passed, the receipt was identical and originals were preserved.
These checks do not establish the universal topological claims. The critic's
six improvements were applied before freezing: individual versus universal
visits, rational division through a real lift, transient offsets/endpoints,
exact indexing/diagonals, equivalence rather than a weaker proven premise, and
the irrational model's limited scope. Its missing fixed-entry estimate remains
open; same-session criticism is not independent review.

Reviewer `/root/generating_review` completed independent changed-file review
under the Codex replacement procedure in
`/tmp/pi-m4-rational-entry-review-20261127/`. The frozen diff SHA-256 is
`c7420b16771fc5abb72845de9e28982fba27dfd9dc344151da8e7c761059aa85`;
the full returned `review.md` has SHA-256
`f9f00b5d95f01803584b348830bb6d3e84f0252f85e5e1b15ca9d8d4dddf6348`.
**Defects:** none. **Nonblocking improvements:** none requested.
**Open questions/missing evidence:** none additional for the stated results;
the fixed-entry/family all-target estimate remains unproved and equivalent to V.
No finding was omitted or deferred, and no substantive repair required follow-up.

The reviewer reconstructed the invariant, exact entry transfer, fixed-family
argument, grid normalization and irrational countermodel. It inspected the full
report, critic, source contract, checker, manifests and receipts, surrounding
finite-entry claims and actual Orbit/Tail interfaces. All five file and 19
evidence hashes matched. Both fully read adversarial guides were retained with
unchanged hashes verified. Review was read-only inspection, hashing and
mathematical reconstruction: no checker, probe, build, extractor, mutation,
service or delegation ran. Execution results remain caller evidence.
Documentation, working/staged whitespace and post-commit scope/preservation
checks are retained with the packet. The entry-precision and quantitative-entropy
investigations are excluded. No V/M4 acceptance or new Lean theorem is claimed.

## Entry precision and quantitative hole transport — 2026-11-27 UTC

Baseline is local commit `358c9401e0e0a3d24050982613a92f9840bb904d`.
The six-path documentation scope is `m4-prime-defect-boundary.md`,
`m4-generating-functions.md`, `proof-plan.md`, `research-log.md`,
`m4-handoff.md` and this record. No Lean, dependency, tool, pin or unrelated
workspace change is included. The handoff's latest pointer is updated.

The frozen entry-precision and entry-entropy packets retain full reports,
input contracts, same-session critics, checkers, receipts and manifests.
Parent full reconstruction checked the raw shift matrix, exact valuation
criteria, canonical gauges and budget, finite-cover counts, actual order
bound, dimension argument, Stieltjes constants and diagonal countermodel.
Unchanged-copy replays passed: precision 1,507 checks with identical receipt;
entropy v2 3,791 checks with UTC-only difference; both child exits 0 and all
frozen originals preserved. These checks do not prove universal assertions.

Precision v2 corrects a signed-floor linearity sentence and clarifies which
normalized residual its bound measures. V3 contains a parent-proposed budget
corollary reconstructed by the worker. Entropy v2 changes only the checker
square-root endpoint to integer isqrt and restricts the countermodel's
finite-omega claim explicitly to rational entries. The parent inspected these
supplements; this is not independent review. Same-session critics retain the
unknown epsilon stencil and missing hole-address/fixed-family estimate.
Their stated scope/quantifier improvements were applied before freezing;
the additive corrections qualify their earlier no-defect wording.

Reviewer `/root/generating_review` completed the initial independent review
with both adversarial guides under the Codex replacement procedure. The packet
is `/tmp/pi-m4-entry-costs-review-20261127/`; frozen diff SHA-256 is
`4400c78045614d518a67dc4dc02fc3f26ba6ac8d76391ca2110eaccce9174c06`.
The full `review-initial.md` has SHA-256
`9ae502251237340659383403a808dc2161b77fb486496b49a481ad09df077df1`.

**D1, resolved by focused review:** production now requires the strong
simultaneous precision for all sufficiently large admissible k, so v_p(k)
is unbounded. Merely unbounded k was insufficient: r=s=p^2 retains level 2
at arbitrarily large p-coprime k. The frozen worker report already had the
correct condition; this is a production quantifier repair, requiring no new
checker execution. **Nonblocking improvements:** none requested.
**Open questions/missing evidence:** none additional for the scoped claims.
The actual epsilon estimate and moving-hole/fixed-family bridge remain open.

The reviewer reconstructed both complete arguments and their scope limits,
read reports, critics, contracts, all supplements and complete checker sources,
and verified six file and 46 evidence hashes. Both fully read guides retained
their verified hashes. Review was read-only inspection and reconstruction;
no executable check, extraction, mutation, service or delegation ran. Caller
receipts and previously assessed paper inputs retain their stated limits.
Focused follow-up inspected diff SHA-256
`654da61ff243cd65dff2cac5b5637dca4ff85c4adf3941dd33799147bc9a6493`,
all six file and 46 original evidence hashes, and the unchanged guide hashes.
Its full `review-followup.md` has SHA-256
`2b0dfb3ac6ce6441d5886ba600a3f81caed26ac8a62a8a8fbee53b248b094fb2`.
D1 is resolved with no new findings; no review item was omitted or deferred.
The stronger quantifier admits k=p^j for arbitrarily large j, which forces
both shifts to zero. No executable check was needed for that repair.
Caller documentation, working/staged whitespace and post-commit scope and
preservation checks are retained with the packet. The quadrature investigation
is excluded. No V/M4 acceptance or new Lean theorem is claimed.

## Gaussian prefixes and irrational analytic moment models — 2026-11-27 UTC

Baseline is local commit `ae152090219c118fa8fe8a59813f64d43a1852a8`.
The five-path documentation scope is `m4-rational-forcing.md`,
`proof-plan.md`, `research-log.md`, `m4-handoff.md` and this record. No Lean,
dependency, tool, pin or unrelated workspace change is included.

The frozen `/tmp/pi-m4-fresh-mechanism-reset-20261127/` and
`/tmp/pi-m4-analytic-moment-model-20261127/` packets retain full reports,
source/input contracts, critics, checker sources, receipts and manifests.
The parent reconstructed their orthogonality, rationality, positive error,
comparison-window and nondensity arguments, and the infinite rational greedy
construction with its exact finite moment sums, common analytic neighborhood
and endpoint constants. The latter was parent-proposed and worker-reconstructed;
neither that agreement nor the same-session critics is independent review.

Unchanged-copy replays passed, Gaussian 444 and analytic 150 checks, both
exit 0 with identical JSON receipts and preserved originals. They do not
instantiate the infinite choices or prove universal claims. The parent opened
the primary publisher PDF and visually inspected rendered Theorem 1 pages
65–66; `parent-source-inspection.json` retains command, exit and hashes.
This resolves Gaussian critic Q2's worker image limitation without altering
its frozen record. Its I1–I2 and analytic I1–I3 were incorporated before
freezing: rational-valued versus rational-function forcing, the valid diagonal
consumer, relative analyticity, finite-versus-infinite period relations and
uncontrolled heights. Their missing early-window/global arithmetic estimate
and finite-diagnostic limits remain explicit.

Independent changed-file review by `/root/generating_review` is complete under
the Codex replacement procedure, with both full adversarial guides and their
unchanged hashes verified. The frozen packet is
`/tmp/pi-m4-moment-models-review-20261127/`; its diff SHA-256 is
`e9c3a76190dd9c4346ffe561f190c7f610eeffca4cfbfc70484e9d7a6c15ae98`.
The complete response is retained as `review-full.txt`, SHA-256
`8ae1eac7d4d42a1112c742f5037eb0fff40b1ab2f8bdc535321c8fe42701b13e`.
All five scoped file hashes and 34 evidence hashes matched. **D/I/Q: no
defects, no requested improvements, and no additional evidence gaps.** The
reviewer independently reconstructed the Gaussian/error and infinite analytic
arguments, checked the actual Series/Orbit/Tail interfaces, and visually
inspected both primary theorem pages, resolving the worker's Q2 limitation.

The missing actual early-window visit remains explicit; fixed-model nondensity
does not refute the growing-order consumer. The analytic construction loses
finite rational-function forcing and denominator control. Review was read-only
inspection, hashing, source-image inspection and mathematical reconstruction;
no checker, probe, build, extractor, mutation, service or delegation ran.
Finite executions remain caller evidence and do not certify the infinite
construction. Subsequent changes record this result only. The controlled-
denominator follow-up is excluded. No V/M4 acceptance or new Lean theorem is
claimed; B4/P3 premises remain unchanged.

## Arithmetic moment models and the analytic-family limit — 2026-11-27 UTC

Baseline is local commit `9a4b896a96d8d00f5d8a7804d3a7479013ca2d48`.
The six-path scope is `m4-rational-forcing.md`, `m4-prime-defect-boundary.md`,
`proof-plan.md`, `research-log.md`, `m4-handoff.md` and this record. No Lean,
dependency, tool, pin, audit or unrelated workspace change is included.

The four frozen packets are `/tmp/pi-m4-controlled-moment-model-20261127/`,
`/tmp/pi-m4-exact-envelope-model-20261127/`,
`/tmp/pi-m4-congruence-moment-model-20261127/` and
`/tmp/pi-m4-analytic-congruence-cost-20261127/`. They retain complete reports,
input/source contracts, separate same-session critics, exact checker sources,
receipts and immutable manifests. The last is parent-generated. The parent
read and reconstructed all four, including the universal-history interface
needed to assemble the analytic and pointwise-congruence model. This is not
independent review. The official DLMF Jacobi conditions and Chebyshev formula
were inspected; no source supplies a visitation theorem.

Unchanged-copy replays passed 42,823, 28,412 and 10,757 checks for the first
three packets, all exit 0; receipts are identical except the arithmetic
packet's UTC. Frozen originals are unchanged. The parent's cost checker and
replay passed 24,118 checks, exit 0, identical receipts. All are finite algebra,
synthetic perturbation/sieve and exact enclosure diagnostics. They do not
instantiate the infinite choices or certify analytic/PNT conclusions.

Worker improvements were incorporated before freezing: natural versus actual
reduced denominators, precise analytic variable, changed finite-period relation,
uniform coefficient intervals, two-residue sieve for both companions, exact
initialization and the restriction to pointwise laws. Parent criticism retains
the necessary-versus-sufficient Newton distinction and the possibility of
correlated constructions despite the excessive modulus. Missing actual
visitation and finite-check limits remain explicit.

Independent combined review by `/root/generating_review` is complete under
the Codex replacement procedure, with retained full readings and unchanged
hashes of both adversarial guides. The frozen scope is
`/tmp/pi-m4-arithmetic-models-review-20261127/`, diff SHA-256
`8309a439749a05fa31c6651778d74fd2e3ca25a2b19f4bd1712625e846b51311`.
The complete returned review is `review-full.txt`, SHA-256
`c55c56440bccef069b89a10754613e0457667e1d4b0be32cdc5a4e7b96bbf40b`.
All six production hashes and 57 evidence hashes matched. **D/I/Q: no defects,
no requested improvements, and no missing evidence blocking the scoped claims.**
The possibility of correlated full-family models remains explicitly open.

The reviewer independently reconstructed the uniform analytic interval and
perturbation-grid transfer, both-companion sieve and pole survival, and the
Newton factorial/clearing/primorial calculation. Initialization, target order,
source conditions and the pointwise/full-family distinction were checked.
The actual real-phase/canonical-floor implication remains missing. Work was
read-only inspection, hashing and mathematical reconstruction; no checker,
probe, build or mutation ran. Execution and preservation remain caller evidence,
and prior Coleman/PNT results remain paper inputs. Subsequent edits record
this result only. The fresh analytic-family consumer inquiry is excluded.
No V/M4 acceptance or new Lean theorem is claimed.

## Continuous p=17 defect and the fixed eight-pole family — 2026-11-27 UTC

Baseline is local commit `868a092c7797065f90b5a73d5d0222d69d0f7a88`.
The five-path scope is `m4-logarithmic-constraints.md`, `proof-plan.md`,
`research-log.md`, `m4-handoff.md` and this record. No Lean, dependency, pin,
audit, tool or unrelated workspace change is included.

Frozen evidence is `/tmp/pi-m4-analytic-family-consumer-20261127/`, including
the complete report, exact source contract, same-session critic, checker,
receipt, source image, input snapshots and immutable manifest. The parent
read and reconstructed the argument, including its linear constant-boundary
extension to r=8 and its retained Coleman input. The original Brumer Theorem 1
and definitions were visually inspected on the publisher's p.121 image;
the complete source proof was not accessed. Unchanged-copy replay passed 825
finite algebra checks, exit 0, identical receipt and preserved originals.
Those checks do not prove Brumer, analytic convergence, Coleman continuation
or any visitation claim.

Worker I1 was incorporated before freezing by giving the primitive identity
and its domain/exponent justification. I2 is retained by suspending further
same-family classification without a real consumer. Q1–Q2 remain open:
infinite full-family models and reconstruction from actual avoiding carries.
The parent additionally clarifies that raw seed continuity is not invariant
under integer shifts preserving all canonical orbit values. This agrees with
the earlier reviewed rational-entry calculation.

Independent changed-file review by `/root/generating_review` is complete under
the Codex replacement procedure, with retained full readings and verified
unchanged hashes of both adversarial guides. Frozen scope is
`/tmp/pi-m4-p17-family-review-20261127/`, diff SHA-256
`cc9c219611e72345aeee50774f856f20c54d06d3f9e8ec642b94c9d9d20e51c2`.
The complete returned response is `review-full.txt`, SHA-256
`f928cf818206c54ebc002237381813dbfb7a0938485a28abecd16b4770231d17`.
All five production hashes and 28 evidence hashes matched. **D: none. I: no
new improvements; worker I1–I2 incorporated. Q1–Q2 retained; Q3 resolved for
paper review.** The generic constant-boundary extension, including r=8,
survived independent reconstruction; that is not kernel certification.

The reviewer visually inspected the original source theorem and reconstructed
the log-basis application, rank-six kernel, primitive normalization, continuity,
asymptotics and raw-seed qualification. Read-only inspection, hashing, image
inspection and mathematics were performed; no checker, probe, build or mutation
ran. Execution/preservation remain caller evidence, and Brumer's full proof
was not accessed. Earlier Coleman results remain paper inputs. Subsequent
edits record this outcome only. The active adelic inquiry is excluded.
No V/M4 acceptance or new Lean theorem is claimed.

## Analytic classes, rationality and global period covering — 2026-11-27 UTC

Baseline is local commit `9a9a0403686f235a1c862cd4743a61b12835e3e4`.
The six-path scope is `m4-generating-functions.md`,
`m4-prime-defect-boundary.md`, `proof-plan.md`, `research-log.md`,
`m4-handoff.md` and this record. No Lean, dependency, pin, audit, tool or
unrelated workspace change is included.

Frozen evidence comprises `/tmp/pi-m4-adelic-rationality-test-20261127/`,
`/tmp/pi-m4-fixed-prime-analytic-model-20261127/` and
`/tmp/pi-m4-global-analytic-lattice-20261127/`: reports, input/source
contracts, separate same-session critics, checker sources, receipts and
manifests. Parent full reconstruction covered the common-function criterion,
Newton sufficiency, uniform analytic/arithmetic construction, exact lattice
index, coordinate determinant and the volume-to-covering counterexample.
Dwork's original printed pp.41–42 were visually inspected, including the
theorem's hypotheses; no broader adelic criterion or full zeta proof is claimed.

Unchanged-copy replays passed 1,181 source/identity diagnostics, the fixed-prime
diagnostics including 1,202 synthetic CRT stages, and 12,890 global-lattice
checks, all exit 0. Receipts match except the fixed-prime UTC; originals are
preserved. These finite calculations do not prove Dwork, analytic convergence,
the infinite moment construction, asymptotics, compactness or visitation.
Earlier analytic/arithmetic and PNT inputs remain explicitly paper results.

Worker improvements were incorporated before freezing: exact same-function
and continuation domains, finite rational sums for moments, fixed precision
versus equality, separate perturbation/total radii, the full coordinate map,
uniform cost summation and a toy with collapsing period projection. Missing
all-prime models, denominator noncancellation in the lattice result, actual
period covering and avoidance-dependent carry continuation remain open.
Independent changed-file review by `/root/generating_review` is complete under
the Codex replacement procedure. Both adversarial guides were retained in full
and their unchanged hashes verified. Frozen scope is
`/tmp/pi-m4-analytic-covering-review-20261127/`, diff SHA-256
`68623c8323ce2c55a3d68420cd0c1c8349d82aa137957e063b20dc9883049243`.
The complete returned response is `review-full.txt`, SHA-256
`ffec638b0b547837774f7bda3332c4f193d067297a6a81df5207324681c3d4c0`.
All six production hashes and 41 evidence hashes matched. **D: none. I: no
new improvements. Q1–Q3 retained:** canonical carry continuation, actual period
covering, and the omitted global denominator sieve. These are disclosed
mathematical limits, not evidence failures for the scoped diagnostic claims.

The reviewer inspected the original theorem pages and independently
reconstructed the central arguments, including small-prime radius cases and
closedness/rationality in the conditional compactness argument. Its work was
read-only file, hash and image inspection plus mathematics; no checker, probe,
build, extractor or mutation ran. Execution and preservation remain caller
evidence. An initial read used incorrect packet filenames; corrected reads
completed without a missing packet or recovery invocation. Subsequent edits
record this outcome only. The two follow-up inquiries are excluded from this
checkpoint. V/Hpi/T/M4 remain open; no Lean theorem or acceptance is claimed.

## Canonical borrows and actual dual estimates — 2026-11-27 UTC

Baseline is local commit `088fa55b625b2c58d3bc5b8bd3017a359601e19e`.
The six-path scope is `m4-generating-functions.md`,
`m4-prime-defect-boundary.md`, `proof-plan.md`, `research-log.md`,
`m4-handoff.md` and this record. No Lean, dependency, pin, audit, tool or
unrelated workspace change is included.

Frozen evidence is `/tmp/pi-m4-canonical-carry-reset-20261127/` and
`/tmp/pi-m4-actual-period-projection-20261127/`, including complete reports,
contracts, separate same-session critics, checker sources, receipts and
manifests. The parent reconstructed the borrow endpoints, transition spacing,
sentinel transfer, changed-phase discriminator and Hadamard distinction; and
the orthogonal Wronskian, endpoint integrals, optimized determinant lower
bounds and primitive-row scope. No new external source was introduced.
Prior analytic/PNT results and the referenced finite-alphabet theorem retain
their earlier paper status.

Unchanged-copy replays passed 31,883 and 613 exact checks, both exit 0,
identical receipts and preserved originals. They are synthetic or symbolic
diagnostics, not actual pi phases, universal asymptotic proofs or kernel
certificates. Worker improvements retain the canonical range beyond boundedness,
whole corrections versus transitions, ordinary versus Hadamard multiplication,
optimal versus natural period alignment, primitive witnesses versus bounded
ones, and full-box versus feasible-subset norms. No V consumer is established.

Independent changed-file review by `/root/generating_review` is complete under
the Codex replacement procedure, retaining full readings and verified unchanged
hashes of both adversarial guides. Frozen scope is
`/tmp/pi-m4-borrows-duals-review-20261127/`, diff SHA-256
`f3f760faa4ae12df246efc0b09355423b973ea3d414e4c1b734fc985435f4f87`.
The full returned response is `review-full.txt`, SHA-256
`f7612769ec3a6fa2d012778c8c5e0c56fa488d447e23e3255570443b7feffc90`.
All six production hashes and 25 evidence hashes matched. **D: none. I: no
new improvements. Q1–Q2 retained:** the missing word-indicator estimate and
full-lattice geometry. Neither blocks the scoped diagnostic claims.

The reviewer independently reconstructed the critical arguments, including
the optimized lower bounds and primitive-witness scope. Work was read-only
inspection, hashing and mathematics; no checker, probe, build, extractor or
mutation ran. Execution and preservation remain caller evidence; prior analytic,
PNT and finite-alphabet results retain their paper status. Subsequent edits
record this outcome only. The two-series investigation is excluded. V/Hpi/T/M4
remain open, B4/P3 retain visitation premises, and M5 is excluded.

## Growing stencils, prefix content and native carries — 2026-11-27 UTC

Baseline is local commit `f7a2d22080a80f5dbd08068cc119079924005257`.
The six-path scope is `m4-approximation-interfaces.md`,
`m4-prime-defect-boundary.md`, `proof-plan.md`, `research-log.md`,
`m4-handoff.md` and this record. No Lean, dependency, pin, audit, tool or
unrelated workspace change is included.

Frozen evidence is `/tmp/pi-m4-two-series-coupling-20261127/`,
`/tmp/pi-m4-growing-stencil-test-20261127/` and
`/tmp/pi-m4-prefix-content-test-20261127/`, each with complete report,
contract, same-session critic, checker source, receipt and immutable manifest.
The parent generated the prefix-content candidate; a separate research worker
verified it. That is not the independent integration review. Parent full
reconstruction covered the native carry/omega-set distinction and additive
countertest, uniform optimized stencil error including actual content, and
both polynomial-witness chain regimes with finite other-prime clearing.

The production zero-order conclusion explicitly combines the content bound
with the already reconstructed raw-prefix norm. The arithmetic report leaves
that norm as an external premise; the earlier exact prefix-tail identity and
two-coordinate determinant discharge it at arbitrary large cutoffs. No small
content-to-bounded-feasibility inference is made.

Unchanged-copy replays passed 2,078, 16,660 and 32,679 exact checks, all exit 0.
The first and third receipts differ only in UTC; the second is identical.
Frozen originals are preserved. All are coefficient, symbolic or synthetic
diagnostics, not actual pi phases or certificates for the universal proofs.
No new external source is introduced; earlier analytic/PNT inputs retain
their paper status.

Same-session corrections retain principal angle branches, omega rather than
finite-orbit equality, full trajectory versus marginal information, and
actual forcing lost by the additive countertest. The stencil proof accounts
for nonprimitive rows and interior concentration. The prefix construction
states the strict zero-prefix convention, minimal threshold and finite
clearing horizon. Its attempted matching lower bound was withdrawn with an
exact full-lattice counterexample; only the upper bound survives.
Independent changed-file review by `/root/generating_review` is complete under
the Codex replacement procedure. Full readings of both adversarial guides
were retained and unchanged hashes verified. Frozen scope is
`/tmp/pi-m4-stencil-content-review-20261127/`, diff SHA-256
`cffe8845fee7be76bbe392d7a9fabe7558c717f9f2fdb6f396825e4baf1e0f95`.
The complete returned response is `review-full.txt`, SHA-256
`d5e556ace7e75191b4ee5791dd287d04a73444b205a44f74750f0d8d96540223`.
All six production hashes and 32 evidence hashes matched. **D: no unresolved
defects. I: none required. Q1–Q2 retained:** bounded feasible-lattice geometry
and actual joint-carry distribution. The withdrawn lower bound remains excluded.

The reviewer independently reconstructed all three arguments and the new
zero-order norm interface, rereading the prior tail/determinant report. It
also confirmed receipt equality with UTC fields removed where applicable.
Its work was read-only inspection, hashing and mathematics; no checker, probe,
build, extractor, mutation or service call ran. Execution and preservation
remain caller evidence. Prior analytic, orthogonal-polynomial and PNT inputs
retain their paper status. Subsequent edits record this outcome only. The
fresh positive-consumer inquiry is excluded. V/Hpi/T/M4 remain open, with
B4/P3 visitation premises unchanged.

## Carry density and source bridges — 2026-11-27 UTC

Baseline is local commit `062667e49a715e9c3e89d42b3d7857fa62ec4698`.
Scope: `m4-generating-functions.md`, `proof-plan.md`, `research-log.md`,
`m4-handoff.md` and this record. No Lean, dependency, pin, audit, tool or
unrelated workspace change is included. Independent integration review by
`/root/generating_review` is complete under the Codex replacement procedure,
with both adversarial guides.

The parent supplied the base-16 Kempner carry-density candidate; a separate
research worker verified its all-prefix estimate and source map. This does not
replace independent integration review. The original Shallit paper was
retrieved from its author's site and pages 2--5 and 7 of that version rendered
and visually read. The claim uses the folding recursion only from v=1 and
retains the changed initial state. No rationality claim about that state is
made. The new source-to-contract limit is a comparison example, not V.

The frozen report, source contract and separate same-session criticism are in
`/tmp/pi-m4-bounded-quotient-borrows-check-20261127/`. The parent fully read
them and the checker and reconstructed the argument. An unchanged-copy replay
passed 5,692 exact finite checks, exit 0, with UTC-only receipt differences
and all seven original files preserved. These cover constructed continued
fractions, coefficient bounds, prefix counting and synthetic borrow algebra;
they compute no actual pi phase or tail and do not certify the universal proof.
Same-session I1--I3 retain the folding restriction, all-prefix count and optional
model premises. The optional model consequence is not integrated in production;
its scratch applicability alone is not a new visitation consumer.

The separate logarithmic-determinant bridge packet is
`/tmp/pi-m4-logarithmic-determinant-bridge-20261127/`. The parent read its
complete assessment and criticism, verified all four Git blob/byte identities,
and checked the required approximation and parameter-gap statements in the
source. It does not accept or refute the preprint's claimed theorem, or review
its geometric proof. Avoidance does not supply the determinant's approximation
input; counting allowed numerators does not change its transverse-index count.
Same-session D1--D4 are retained as rejected application steps; I1 is implemented
by stopping that unnecessary proof audit, and Q1 (a new content or cancellation
estimate) remains unsupported. These are application limits, not alleged
defects in the source theorem.

The preceding fresh pass had no positive result. Its optional geometric-sample
interpolation diagnosis is not integrated as a reviewed mathematical claim;
its checker has not been replayed. Documentation and whitespace checks passed
before review preparation. All 17 protected Lean/pin files and 11 unrelated
files match the preceding preservation receipt. Frozen scope is
`/tmp/pi-m4-carry-source-review-20261127/`, diff SHA-256
`9cdac694432154a8d6dc0f06e38df5abe10a7766f7c386b2ec12e3139e8d45dd`.
The complete returned response is `review-full.txt`, SHA-256
`ae759389ac3622ab3c2041d255f3f461933e9a33c1157aa54dde96d4ad20e356`.
All five production hashes and 35 evidence hashes matched. **D: none.
I: none required. Q1--Q2 retained:** the actual zero initialization and the
missing determinant approximation/cancellation input. Neither blocks the
scoped negative assessment; both prevent inferring V.

The reviewer reconstructed the carry bounds, continued-fraction specialization
and source-application limits, visually read the source pages, inspected the
local Lean interfaces, and confirmed UTC-only receipt differences. Its work
was read-only inspection and mathematics, with no checker, probe, build,
extractor, mutation or service call. Execution remains caller evidence.
Both full guide readings were retained and their unchanged hashes verified.
Subsequent changes record this outcome only. Research continues; V/Hpi/T/M4
remain open, B4/P3 retain visitation premises, and M5 is excluded.

## Sparse block source comparison — 2026-11-27 UTC

Baseline is local commit `0c666a0c335d84c25895c7565ea42dd6e4de7be4`.
Scope is the new research-log and handoff entries plus this record. No Lean,
dependency, audit, tool or unrelated workspace change is included. Independent
Codex review by `/root/generating_review` with both guides is complete.
The supplied source bridge report
is `/tmp/pi-m4-fermat-bridge-20261127/report-v1.md`; the research log records
its hash and the inspected source. Parent reconstruction covers the integer
Lambert coefficients, polynomial residue mesh and fixed-lattice obstruction.
The source's external Lean archive and its separate frequency/nonnormality
claims are not verification evidence for this application.

The rational-prefix pass found no new consumer, and the determinant variation
duplicates an existing assessment. No new result is claimed for either.
Documentation and whitespace checks passed, and the 17 protected plus 11
unrelated file hashes match the preceding preservation receipt. A separate
global-dual investigation is ongoing and excluded from this review scope.
No actual pi digits or phases were searched. V/Hpi/T/M4 remain open.

Frozen scope is `/tmp/pi-m4-sparse-source-review-20261127/`, diff SHA-256
`2a549dbccac131b5337154099c30f2047c5ce1d95b288f25ff821eaf52f48458`.
The complete response is `review-full.txt`, SHA-256
`8dccc623a1fceb2f379bc6d245d4e94e0221a5eb07b4ee343a80125d0387b09e`.
**D: none. I1: implemented** by updating the handoff's latest-continuation
link. **Q1: retained open**, the missing actual-pi integer-residue identity;
it blocks a visitation inference, not this scoped negative application.
The reviewer reconstructed the argument, read all four source-page texts,
visually inspected pp.1--3 and verified all three production and eleven
evidence hashes. Both retained full guides have unchanged verified hashes.
Checks and preservation remain caller evidence; the reviewer performed no
checker, build, extractor, probe, mutation or service call. Subsequent edits
implement I1 and record this outcome only. The global-dual inquiry continues
separately, with no result integrated here.

## Finite covering and rational functional — 2026-11-27 UTC

Baseline is local commit `b114f4bd2fd46cecf8bf26bdb81d7d0015c8c44f`.
Scope: `m4-prime-defect-boundary.md`, `proof-plan.md`, `research-log.md`,
`m4-handoff.md` and this record. No Lean, tool, dependency, pin or unrelated
workspace change is included. Independent exact-diff Codex review by
`/root/generating_review` is complete, using both adversarial guides; the
separate research verifications below do not replace it.

The N50 verifier independently reconstructed the original moments, every
orthogonality equation, both full-lattice bases, original uncleared Newton
conditions and all-target rounding argument. Its D1--D5 are resolved by those
checks and the finite-only statement. I1's simpler direct-coordinate bounds
are used. Q1--Q2 remain open: uniform future covering and subsequent infinite
model/denominator obligations. The parent read the full report, criticism and
checker, then replayed it with only the output-directory line changed:
2,680 checks, exit 0, identical receipt/certificate and 11 frozen files intact.
The original report's "unchanged-copy" phrase is inaccurate about that path
change; the production assessment explicitly corrects it. No search heuristic
was replayed or accepted as proof. The exact independent verifier is
`/tmp/pi-m4-n50-certificate-verification-20261127/verify-v1.py`, SHA-256
`a859f37de557dc0f31be69f74b29eb22a37fea141fe2b2cd82ff60746ee7887f`.

The single-functional sketch received separate read-only criticism from
`/root/fermat_neighbor_bridge`, captured in full at
`/tmp/pi-m4-one-functional-review-20261127.txt`. D1 (rationality of B) and D2
(determinant sign) were corrected; I1 explicitly defines the zero-prefix
lattice. Q1 retains the unproved uniform basis family. The reviewer reconstructed
the general bounds and found no remaining defect, with no checker execution.
These are sufficient conditions, not a successful infinite construction.

The earlier rational slice and thin projection remain diagnostics. Parent
unchanged-copy replay of the slice passed 2,547 exact checks with an identical
receipt; the projection's 2,460 exact assertions are caller evidence, not an
independent verification. The original forced-prefix/reduction packet's
180-second cap was not rerun. Only its elementary K=1 obstruction and measured
timeout enter the mathematical assessment. No asymptotic conclusion is inferred
from finite thresholds or volumes. The current uniform-dual investigation is
excluded from this checkpoint's mathematical claims. V/Hpi/T/M4 remain open.

Frozen scope is `/tmp/pi-m4-finite-cover-review-20261127/`, diff SHA-256
`31741eeaedad9e47618df153f540034576f88562c21ab95d37f8a4d1ef0c5656`.
The complete response is `review-full.txt`, SHA-256
`8dd7b37905322c3b0982eecfc56eee3b8fbaa1084500a4d105fdb5d376777a5d`.
**D: none. I: none required. Q1: resolved:** the reviewer requested an explicit
matrix dimensions/types check; the caller confirmed 19 rows of 19 Python
integers, with source hash unchanged. The supplemental receipt is
`integer-transform-check.json`. **Q2--Q3: retained open:** uniform future
covering, infinite realization/denominator obligations and the absent actual-V
bridge. No search rerun or frozen artifact modification was needed.

The reviewer reconstructed both arguments, verified all five production and
54 evidence hashes, and confirmed the output-path-only replay difference.
The retained full guides have unchanged verified hashes. Binary artifacts were
hash-inspected; exact execution and preservation are caller evidence. The
reviewer ran no build, checker, probe, extractor, mutation or service call.
Documentation (93 files), process tests (38), whitespace and preservation of
17 protected plus 11 unrelated files passed. Subsequent edits record this
review outcome only. No Lean files changed or build was repeated.

## Global arithmetic and integer sampling — 2026-11-27 UTC

Baseline is local commit `8155234c34be6aed22d33b6f45e0392f64ec886a`.
Scope: `m4-prime-defect-boundary.md`, `m4-generating-functions.md`,
`m4-transforms-and-periods.md`, `proof-plan.md`, `research-log.md`,
`m4-handoff.md` and this record. No Lean, tool, pin, dependency, audit or
unrelated workspace change is included. The final exact-diff Codex integration
review is complete, with the scope and outcome recorded below.

The parent read the five complete reports, critics/checkers and reconstructed
their mathematical claims. Byte-unchanged checker replays passed with identical
receipts: uniform dual 1,477 checks, adaptive window 3,288 original prime/order
conditions, continuous sampling 1,137 checks, Poisson 2,589 normalization checks,
and arcsine 36,484 coefficient/synthetic checks. All originals were preserved
(six, six, three, four and six manifest-bound files respectively). The tests
compute no actual pi phases and do not certify universal paper arguments.
The parent verified DLMF 4.24.1 at the interior real point 1/2 and visually
read Tao's original pp.6--8, including the stationary-phase proof. Its
fixed-phase source theorem is supplemented by the explicit uniformity argument.

Separate read-only paper criticism used both adversarial guides:

- `/root/fermat_neighbor_bridge` reviewed the uniform-dual packet. D: none;
  I1's uniform error-constant clarification is implemented; Q1 retains the
  missing full-coordinate norm/value bound. Full response:
  `/tmp/pi-m4-uniform-dual-paper-review-20261127.txt`.
- `/root/generating_review` reviewed continuous sampling and Poisson. D: none;
  sampling I1's integer frequency/window domains are explicit; Poisson has no
  required improvement. Q items retain actual initialization-sensitive sampling
  and cross-scale cancellation. Full responses:
  `/tmp/pi-m4-sampling-paper-review-20261127.txt` and
  `/tmp/pi-m4-poisson-paper-review-20261127.txt`.
- `/root/actual_forcing_recovery` reviewed arcsine and the adaptive window.
  D: none; arcsine I1's direct-to-V offset/error interface is implemented.
  Adaptive I1 requested integer-only prime enumeration: the parent created
  `/tmp/pi-m4-adaptive-window-isqrt-20261127/check-v2.py`, changing only the
  import and square-root operation. Its identical receipt passed, exit 0,
  with originals preserved. Q items retain the actual coupled arcsine remainder,
  global older-coordinate control and period-line covering inside local fibers.
  Full responses: `/tmp/pi-m4-arcsin-paper-review-20261127.txt` and
  `/tmp/pi-m4-adaptive-window-paper-review-20261127.txt`.

The critics inspected evidence and reconstructed arguments without running
checkers, builds, probes, mutations or services. The Poisson critic also
visually read the source; the arcsine critic treated page verification as
caller evidence. Captures and raw packets remain temporary, not durable
archives. The current global-support and fresh strategy inquiries are excluded
from this checkpoint's results. V/Hpi/T/M4 remain open; B4/P3 retain visits.

The frozen integration packet is
`/tmp/pi-m4-global-sampling-review-20261127/`, diff SHA-256
`3b3d7444aca90f436225898159b433b10a5766e5fbb57ad15b9a24e9fdd788ce`.
The complete response is `review-full.txt`, SHA-256
`52f9a4fba2ee6d843e43ae7a40282b7b1b4d071843a6e2171f29d882e1ca8f3f`.
Reviewer `/root/generating_review` found **D: none; I: no new recommendations**.
UD-I1, AW-I1, CS-I1 and AS-I1 are resolved as described above. **Q1 remains
open:** global bounded covering and period-line covering inside local fibers.
**Q2 remains open:** an actual-initialization estimate yielding arbitrarily
late inner-interval hits. These prevent V/M4 acceptance, not this diagnostic
checkpoint. No additional finite replay would discharge either question.

The reviewer independently reconstructed the new arguments, read the complete
diff and relevant evidence, and verified all seven production, 73 evidence
and two guide hashes. Sampling/Poisson packets from the preceding criticism
were confirmed unchanged. Earlier envelope/orthogonal-polynomial contracts
remain paper inputs; source verification and execution limits are retained
above. The reviewer ran no checker, probe, build, extractor, mutation, service
or delegation. Subsequent edits record this outcome only. Documentation
(93 files), process tests (38) and whitespace passed before review; final
validation and preservation are checked again before the local commit.

## Discrete entries and source applicability — 2026-11-27 UTC

Baseline is local commit `0d8b849176116446acdd8edb320656256009ca4b`.
The discrete-grid argument received independent read-only criticism from
`/root/generating_review`, captured in full at
`/tmp/pi-m4-strategy-reset-paper-review-20261127.txt`. **D: none. I1: resolved**
in production: the opposite-parity character pair separates replacement
numerators only, and refutes no actual-sequence rule, universal or eventual.
**Q1--Q2: retained open:** actual canonical-numerator parity and methods that
use additional actual history to select one entry. The critic read all four
manifest-bound artifacts and the parent replay receipt and reconstructed
the interval, count, polynomial-height and raw-congruence arguments.

The parent read the complete report/checker/criticism and reconstructed its
claims, then replayed the byte-unchanged checker in
`/tmp/pi-m4-strategy-reset-parent-replay-20261127/`: exit 0, identical receipt,
all four originals preserved. It passed 575 interval counts, 7,554 entries,
14,988 carry steps, 99 coefficient checks, 460 progression checks, three
primitive products, 288 raw-precision steps, one character pair and 54
actual-denominator cases. Synthetic rational tails retain exact future A;
these checks do not certify the actual irrational-tail construction or
universal asymptotics, and evaluate no actual canonical numerator or pi digit.

The separate source screen received criticism from the same reviewer,
captured at `/tmp/pi-m4-rigidity-source-paper-review-20261127.txt`.
**D: none; I: none required; Q1--Q2: retained open:** a qualifying rational
generating function with actual canonical information, and sufficiently many
rational members of one infinite missing-digit set. Parent and reviewer both
visually inspected Gauss pp.1/18 and Cantor pp.2--3; all 11 evidence hashes
matched. The scope is statement/application inspection, not an audit of the
complete source proofs. Retrieval/rendering are caller evidence.

Both reviews reused full readings of the two unchanged adversarial guides.
The reviewer ran no checker, probe, build, extractor, mutation, service or
delegation. Raw captures remain temporary. Ongoing global/sparse-support
inquiries are not accepted by these paper reviews. No Lean, trust, dependency
or visitation contract changed.

Final integration packet `/tmp/pi-m4-discrete-source-review-20261127/` has
diff SHA-256
`4bfed9e745f6abedbed579d691963cfceb05f13891bced7d8e15ce1939ba1d77`.
The complete response is `review-full.txt`, SHA-256
`b842fa10b276b7bf87c5e3d007087891cd4e325407ba006dd96fa8d59fc85292`.
Reviewer `/root/generating_review` verified all five production, 24 evidence
and two guide hashes and completed the exact-diff review. **D: none; I1:
resolved** as above. **I2: resolved:** the handoff's opening now links to
its latest appended continuation. Focused inspection confirmed the navigation
fix and no substantive drift; the full response is `followup-full.txt` in
the packet. **Q1--Q2: retained open:** actual selection, source application
bridges and global covering. Subsequent edits record outcomes and that link
correction only. Documentation (93 files), process tests (38), whitespace and
preservation of 17 protected plus 11 unrelated files passed before review.
No Lean build was repeated for these documentation-only changes.

## Global support and sparse conductors — 2026-11-27 UTC

Baseline is local commit `1d1410fd3e844d01f91ad2c6427bba6f6830e77a`.
The global-support packet received independent read-only criticism from
`/root/generating_review`, captured at
`/tmp/pi-m4-global-support-paper-review-20261127.txt`. **D1: resolved:**
the exact singleton requires max(K,floor(N/7))<=i<N; the original statement
admitted forbidden zero-prefix indices. **I1: resolved:** the homogeneous
content test only needs possible content primes r>=7. Both repairs were
inspected in immutable report v3, with no other mathematical change.
**Q1--Q2: open:** arbitrary exceptional-support cancellations and the distinct
actual-V bridge. The explicit primitive CRT family is not a short dual.

The parent read and reconstructed the complete report, checker and criticism.
Its byte-unchanged replay in `/tmp/pi-m4-global-support-parent-replay-20261127/`
passed 7,047 exact checks, identical receipt, all eight originals preserved.
The new `/tmp/pi-m4-global-support-isqrt-20261127/check-v3.py` only replaces
floating prime enumeration by isqrt; its identical receipt passed, and the
reviewer inspected that exact delta. Finite Q11 checks concern original
rows, primitive values and coordinate identities; Q11 is not exceptional.
The large fixed Q and universal bounds remain paper mathematics.

The sharp sparse-support packet is
`/tmp/pi-m4-sparse-newton-support-20261127/`. Parent full reconstruction and
byte-unchanged replay passed, exit 0, identical receipt and four preserved
manifest-bound originals. It includes 154 independent conductor-minor checks,
101 global-dual denominator checks, all root/globalization tests and 808
complete-tail scalar minimizations. These finite results do not certify
universal localization or asymptotic sparsity. Independent criticism by
`/root/generating_review` completed, captured verbatim at
`/tmp/pi-m4-sparse-newton-paper-review-20261127.txt`. **D: none; I: none
required. Q1--Q3: retained open:** dense-support cancellation, attainment for
prescribed global a-support, and the separate global-covering/actual-V bridges.
The reviewer reconstructed the local sharpness, complete root interface,
denominator bound and full-tail asymptotic consumer, and verified all four
manifest-bound hashes and replay identity. Executions remain caller evidence.
Final exact task-owned-diff review and focused repairs completed as below.

Both adversarial guides and the replacement procedure govern these reviews.
The completed reviewer performed read-only inspection, hashing and mathematical
reconstruction, with no checker, probe, build, extractor, mutation, service
or delegation. Earlier envelope/orthogonal/Newton estimates remain paper
inputs. No Lean theorem or V acceptance is claimed. The negative-anchor
inquiry is excluded from this checkpoint's mathematical scope.

The frozen five-path integration packet is
`/tmp/pi-m4-global-sparse-review-20261127/`, diff SHA-256
`7e7cf5c5a08903223717765bc80bb2aef3905fe02d79121721d035b32f17d90e`.
Full initial response `review-full.txt` has SHA-256
`9d73183b53db4afcdc9bfe716ef807b0b19ae81df2da2825d424124a16bcc902`.
Reviewer `/root/generating_review` verified all five production, 33 evidence,
two guide and 28 preservation hashes and inspected the entire diff.
**D1/I1: resolved** as above. **D2: resolved:** production now requires m>1,
prime factors at least 7 outside Q, and products of all eligible primes up to
a growing bound for the divergent limit. **D3: resolved:** local chain
coefficients are gamma_m; b_j remains the positive budget. The exact repair
diff has SHA-256
`4056d00fbecc03a6431959dcd004eeaded4a94294295e862567ec332d61b998a`.
Focused response `followup-full.txt` confirms both repairs and no other drift.
**Q1--Q3: retained open:** larger-support cancellation, prescribed global
support attainment, and global covering versus actual V. Documentation
(93 files), process tests (38), whitespace and protected/unrelated preservation
passed. No arithmetic rerun was requested for the domain/notation repairs;
no Lean build was repeated for these documentation-only changes. Subsequent
edits record review outcomes only. This accepts a local research checkpoint,
not V or M4.

## Actual negative history and canonical selection — 2026-11-27 UTC

Baseline is local commit `7268e5525e60106246ebf2160ae4aa29049b9da4`.
Independent reviewer `/root/m4_strategy_reset` completed read-only criticism of
`/tmp/pi-m4-negative-anchor-consumer-20261127/report-v1.md`, SHA-256
`a30351d15e259db56fea364551888437b589f0f07918db7ad423f4897620e7c0`,
its checker, receipt, manifest and completion signal. The full response is
`/tmp/pi-m4-negative-anchor-paper-review-20261127.txt`. **D: none. I1:
resolved:** the new immutable report v2 explicitly states
f_n=bbpRecurrence(n+1) for n>=0 and the quantifiers of C_odd, distinguishing
the raw anchor from the inclusive prefix. Focused response
`/tmp/pi-m4-negative-anchor-followup-20261127.txt` confirms that sole delta
and all five preserved original hashes. **Q1: retained open:** actual lower-even
remainders cannot yet be shown to leave [0,1) arbitrarily late.

The reviewer reconstructed the backward recurrence, strict negative-cell bound,
anchor carry, Q_2 cancellation, both rounding constructions and initial
transition, parity equivalences and continuity witnesses. Both adversarial
guides were read in full and retain their earlier hashes. No checker, probe,
build, extractor, mutation, service or delegation was performed by the reviewer.
Parent unchanged-copy replay at
`/tmp/pi-m4-negative-anchor-parent-replay-20261127/` passed, exit 0, identical
receipt and five preserved originals. Its negative samples and synthetic
rounding checks do not prove the universal identities. Only initialization
and its first transition were checked among actual nonnegative states.
The reflected-graph input and new identities remain paper mathematics.
Final changed-file review completed; ongoing descendant and fresh-selection
inquiries are excluded from mathematical acceptance here.

The exact five-path packet is
`/tmp/pi-m4-negative-anchor-integration-review-20261127/`, diff SHA-256
`910e646b97b77bead4d201045a689b5f50a96555c41c47d62945ace7a4646033`.
The full response is `review-full.txt` in that packet. Independent reviewer
`/root/generating_review` verified all five production, 15 evidence, two guide
and 28 preservation hashes, inspected the entire diff and reconstructed the
identities against the actual recurrence. **D: none. I1: resolved; no new
recommendation. Q1: retained open:** actual canonical parity remains unproved.
Documentation (93 files), process tests (38), whitespace and preservation
checks passed as caller evidence. No Lean build was repeated for these
documentation-only changes. Subsequent edits record review outcomes only;
the checkpoint does not accept C_odd, V or M4.

## Descendant costs and relative forcing — 2026-11-27 UTC

Baseline is local commit `974a8f17f0693156f027ade70552356a3b639626`.
Independent reviewer `/root/m4_strategy_reset` reconstructed the descendant
packet: envelope divisibility, original source rows, completion-independent
norm bound, fixed-prime infinite conclusion and full-tail consumer. Full
response `/tmp/pi-m4-descendant-paper-review-20261127.txt` records **D1:
resolved before review:** the strict certificate needs a nonzero witness.
**I1: resolved:** its strict integer bound permits a certificate at most 1.
The sole follow-up delta is captured in
`/tmp/pi-m4-descendant-followup-20261127.txt`; corrected report v3 has SHA-256
`deaec85f92fdfbd3ce6cc5d08fe1973f5793b4009beeb3b69e5424c7eaadf182`.
**Q1: retained open:** realize the normalized difference using nonzero
admissible defects within all budgets. Exact zero-defect collapse does not
imply full-lattice collapse. Parent unchanged-copy replay passed 1,144 checks,
identical receipt and six preserved originals.

Independent reviewer `/root/generating_review` reconstructed the relative
cyclotomic image, parity fixtures, interval counting, tail-shifted cells and
finite/all-future stabilizer collapse. Full response
`/tmp/pi-m4-canonical-selection-paper-review-20261127.txt` records **D: none.
I1: resolved:** automorphisms fix rational prefixes; the chosen exponential
relation and replacement lifts need separate treatment. The sole clarification
passed follow-up at `/tmp/pi-m4-canonical-selection-followup-20261127.txt`.
Corrected report v2 has SHA-256
`f501be5671dc1f7ef543d8cc92e284e3fd3c367d97eac5cb55520b635e358338`.
**Q1: retained open:** select the actual initialized phase. Parent replay
passed 8,076 checks, identical receipt and four preserved originals; these
finite checks do not prove the growing-block or asymptotic arguments.

Both reviewers reused full unchanged adversarial guides, the replacement
procedure and critic skill. They inspected sources, hashes and receipts but
ran no checker, probe, build, extractor, mutation, service or delegation.
Universal claims retain their paper status. The ongoing grid-escape test and
any optional shorter field-collapse bound are excluded. Final exact task-owned
integration review completed as below; no V/M4 or Lean acceptance is claimed.

The frozen six-path packet is `/tmp/pi-m4-descendant-relative-review-20261127/`,
diff SHA-256
`8450567174caaeade9756dd891826907cd688d2004b16f6f6177991d589d5405`.
Full initial response `review-full.txt` has SHA-256
`34c6639a3c77c74abd68ca9b18f714a48a72dadaec126799f00ae9c5ff03fa28`.
Reviewer `/root/generating_review` verified six production, 31 evidence, two
guide and 28 preservation hashes, and reconstructed the complete integration.
**D1 and both I1 items: resolved** as above. **I2: resolved:** the counting
window is an interval, while each lifted divisor residue class is an arithmetic
progression. The sole repair delta has SHA-256
`f300f93123ecfad6a4e0370ca93c63fb006b244cc92a405dcee1eadf9d247f02`;
`followup-full.txt` confirms it and no other drift. **Q1--Q2: retained open:**
bounded nonzero-defect realization and actual phase selection, with global
covering and V still separate. Documentation (93 files), process tests (38),
whitespace and preservation checks passed as caller evidence. No arithmetic
rerun or Lean build was required for the wording repair. Subsequent edits
record outcomes only; the current grid inquiry remains excluded.

## Finite-grid escape and source limits — 2026-11-27 UTC

Baseline is local commit `c25b65627b8757fc6b10bcef67177feb633fdfba`.
Independent reviewer `/root/generating_review` reconstructed the completed
grid packet, report SHA-256
`33b49c60163ad2a1b3441b332a97d1c23b757d7086e54ffa822f32c6404fd162`.
Full response `/tmp/pi-m4-finite-grid-paper-review-20261127.txt` records
**D/I: none. Q1: retained open:** the particular threshold covering estimate.
**Q2: retained open:** the capped N=3 search is inconclusive. Its completion
is not required to validate the finite claim. C<5 is excluded only for the
stated bound uniform in every N, not an eventual bound with small exceptions.
The reviewer inspected both checker sources and six bound hashes but did
not execute them. Parent unchanged-copy replays subsequently passed with
matching mathematical receipts and originals preserved.

Independent reviewer `/root/m4_strategy_reset` inspected the source packet,
report v1 SHA-256
`00faba698d020c2c1b8eae804fe09cc89b66941093b4ff0b3b391df6e676ef77`.
Full response `/tmp/pi-m4-fractal-separation-paper-review-20261127.txt`
records **D: none. I1: implemented:** explicit b>=3, xi in (0,1), positive
r,q and digit range. Corrected immutable report v2 has SHA-256
`dfae78226ab0ad1e2b6cc4d74140639ccbdb96a645d357ea7888ab685f71ddb8`.
**Q1--Q3: retained open:** canonical-language identification, reduced
replacement denominators, and actual uniform escape/C_odd/V. The reviewer
independently viewed all four rendered source pages and checked thirteen
packet hashes; retrieval/rendering remained caller evidence. The source
proofs and full literature were not audited.

Both reviewers read the required unchanged adversarial guides and replacement
procedure. Neither ran a checker, probe, extractor, build, mutation, service
or delegation. Parent PDF rendering recovered by using a writable temporary
cache; this was a tooling issue, not a mathematical obstruction. The ongoing
shifted-coefficient inquiry is excluded. No universal estimate, Lean result
or M4 acceptance is claimed.

Initial exact integration review completed against the frozen five-path diff
`59b47914b2442223c93c238d6383339630fa021568c47d3125e6c0a1dd5e98b4`
in `/tmp/pi-m4-grid-source-review-20261127/`. Full response is retained as
`review-full.txt`. Reviewer `/root/generating_review` verified five production,
33 evidence, two guide and 28 preservation hashes, reconstructed the integration
and compared parent replay receipts. **D: none. I1: resolved** as above.
**I2: resolved:** explicitly retain 2<=|W|<b from the source's p.1
definition and Delta>0 in the local separation contract. Report v3 preserves
the originals and the additional rendered page; the eight-digit application
is unchanged. **Q1--Q2: retained open:** universal escape and source-to-actual
orbit bridges. The focused repair review passed. Publication-ref changes
and the newly bounded meta-plan pass are recorded separately from mathematics.

The complete repaired diff has SHA-256
`63748ae9d7e2fdd98e91293080d0d0853aeadc793e97cafb8bf0dbb56a315cac`;
its diff-of-diffs against the original has SHA-256
`3c11f210664a8c828d629951200c6d059094c4c45b78087f5c23bb635e9c60a2`.
Full initial and focused responses have SHA-256, respectively,
`8eca58d145a32908eb5da043c6f62f9584dd1fbc15fd98c2bbd58c407873b830`
and `bdea12a0417f83314c9b9712178acbc97c29145da78cacb3419499385f1e3bf0`.
The focused review verified all revised production/extra-evidence hashes and
the unchanged originals, with no further finding. Documentation (93 files),
process tests (38), whitespace and preservation checks passed as caller
evidence. No Lean build was repeated for this documentation-only checkpoint.
Subsequent edits record review outcomes only; the ongoing research is excluded.

## Rational gauges and conditioned endpoints — 2026-11-27 UTC

Baseline is local commit `890a4e0f2a390998c423c2235e0ee3287c24ea41`.
Independent reviewer `/root/global_dual_recovery` reconstructed the original
lag packet, report SHA-256
`64a6243355fdecfe31e598c9680b18e06d20188282fe5f86c9ca567935f93344`.
Full initial response `/tmp/pi-m4-rational-lag-paper-review-20261127.txt`
records three defects. **D1: resolved:** require nonzero W in the ancillary
coefficient-norm bound. **D2: resolved:** specialize truncation signed errors
to beta=0; even beta preserves parity but changes the signed error.
**D3: resolved:** withdraw the overbroad survivor limitation and retain the
exact matched-endpoint correlation and its finite-grid estimate.

The authoritative correction/extension is
`/tmp/pi-m4-endpoint-conditioned-clarification-20261127/report-v2.md`,
SHA-256 `606c85e7b81ace8ef89882a46c7769b79198481e76e4bf959849969c874bb604`.
The original lag packet and the worker's first extension remain immutable.
Full focused response `/tmp/pi-m4-rational-lag-followup-20261127.txt`
reconstructs the endpoint interval, uniform parity-word pushforward,
component/Mobius count, fixed-horizon exponent, growing-truncation range
and exact resonance-bound negativity. It finds all D1--D3 resolved and no
new defect or required improvement. **Q1: retained, narrowed:** long-horizon
estimates, actual-seed selection and intermediate model-carry transfer remain
unproved. None supplies actual escape, C_odd or V.

Both reviews applied the two required adversarial guides and the current
replacement procedure. The reviewer inspected source/checkers/receipts and
parent reconstruction but ran no checker, probe, build, extractor, service,
mutation or delegation. Parent unchanged-copy replays passed 1,971 initial
cases and 1,400 complete synthetic set comparisons with identical receipts;
all bound originals were preserved. Those finite checks do not establish
the universal or asymptotic paper claims. Final exact changed-file review
completed as below. The separate meta-plan pass and any subsequent research are
excluded; no Lean or M4 acceptance is claimed.

The frozen five-path diff is retained in
`/tmp/pi-m4-gauge-endpoint-review-20261127/`, SHA-256
`05a69aae6e6d952285b9e1f00ab4f4e4f8a20d5e52ac93c26f4d6c9b3d0b4c78`.
Full response `review-full.txt`, SHA-256
`6916edfb0b61636a00366c287d7a2f109219173b437208c6698d415dde734fc3`,
is retained with the manifest and caller receipts.
Reviewer `/root/generating_review` independently reconstructed the
integrated argument and checked all five production, 24 evidence, two guide
and 28 preservation hashes. **D1--D3: resolved. New D/I: none. Q1: retained**
as the narrowed mathematical obligations above. Documentation (93 files),
process tests (38), whitespace and preservation checks passed as caller
evidence; no Lean build was repeated for these documentation-only changes.
Subsequent edits record outcomes only. The new bounded recovery is excluded.

## Progression conductors and recovered ideation — 2026-11-27 UTC

Baseline is local commit `390730c8b88922a55dd0306e1f49ce6e9b06029c`.
Independent reviewer `/root/generating_review` reviewed the completed packet
`/tmp/pi-m4-progression-dual-support-20261127/`, report SHA-256
`81f529634d63eb7650a2a0daa58f83c65ff6b1857ba63399c49e0a2dd45b4166`,
and the compact recovered meta screen, SHA-256
`a083329fa7f9644c347b2029a66da3bdba0322c537e569b57788d5cdbc8c4ad6`.
Full response is `/tmp/pi-m4-progression-paper-review-20261127.txt`.

**D: none. I1: deferred:** determining the exact conductor when extra prefix
zeros remain would improve a finite interface, but is unnecessary for the
proved sandwich/asymptotics and does not remove the primorial barrier.
**Q1: retained open:** a complete-norm bound for arbitrary cancellations at
exceptional progression tops. **Q2: retained open:** comparison-class results
do not select the fixed initialized BBP trajectory or establish V. These are
limits of the claimed result, not missing validation of its conditional math.

The reviewer reconstructed the root adjustment, all-prime localization,
finite-prefix isolator, p|Q sampled row, exact-conductor primitivity,
asymptotic/full-tail consumer and exposed-coefficient normalization. It also
checked the raw homogenization and quadratic-norm counterfixture in the meta
screen. Both required adversarial guides and the critic skill were applied.
The worker's self-criticism was explicitly not treated as independent review.

Parent unchanged-copy replay passed 8,430 checks, including 2,968 original
uncleared rows, with a byte-identical receipt and all six original artifacts
preserved. The meta receipt covers only the symbolic polynomial identity and
A(1) counterfixture, not the worker's unstored checks. The reviewer inspected
the sources and hashes but ran no checker, probe, build, extractor, service,
mutation or delegation. No Lean, actual phase, covering or V claim follows.
Final exact changed-file review completed as below. The two new bounded inquiries
are excluded from the accepted mathematical scope.

Documentation (93 tracked Markdown files), process tests (38) and working
whitespace checks passed. No Lean build was repeated for this documentation-only
checkpoint; protected Lean, audit and dependency files remain unchanged.

Initial exact integration review completed against the five-path frozen diff
`03c6269b3842c3f6e1ebbea75b63bd3a18b4de78a6ed4334f51772da191013bf`
in `/tmp/pi-m4-progression-review-20261127/`; full response is
`review-full.txt`. All 22 manifest-bound and 28 preservation hashes matched.
**D1: resolved in focused review:** restore fixed K,Q,B and actual tops
ell tending to infinity in the liminf consequence. Merely increasing the
ambient cutoff permits a fixed short small-top dual; the authoritative paper
report already retained the growing-top hypothesis. **I2: implemented:** update
the handoff's latest-continuation link. **I1: deferred; Q1--Q2: retained** as
above. No original scratch artifact changed. Focused repair review passed with
no further finding. Its full response is `focused-review-full.txt` in the same
packet. The repaired full diff has SHA-256
`caed1d6eeea7d1a7ac0e8e76493c0f50fed03caa61aa89b51640e9380ccae239`;
the diff-of-diffs has SHA-256
`e2ce3f415f5bcaddc7f6bd17da05ddaf664387c03ad6b0d6ae05188f1b4f70ab`.
All revised production, original evidence and guide hashes matched. The
documentation and whitespace reruns passed; the process tests remained
unaffected. Subsequent changes record review outcomes only.

## Polynomial norms and logarithmic source limits — 2026-11-27 UTC

Baseline is local commit `f18bcb21d09dbbfc3d14f32f7361d780749b3c9e`.
Independent critic `/root/generating_review` reviewed the full polynomial
packet, original report SHA-256
`d1071452795ecd5bbffefaeb7f7735d5feebbb400be031ad2a4f85e0b7e7ad41`.
Full initial and focused responses are
`/tmp/pi-m4-dual-polynomial-paper-review-20261127.txt` and
`/tmp/pi-m4-dual-polynomial-focused-review-20261127.txt`.
**D: none. I1: implemented and verified:** the retained normalized row
requires K<=ph-1<N; untruncated identities have broader scope. Immutable v2
has SHA-256 `5b06f6a56ffb7827ece1b301ce0d490829dea2fb5d30ac737b05315666290c66`.
**Q1: retained open:** coupled arithmetic control of the complete quadratic
ratio. **Q2: retained open:** target-sensitive covering and actual selection.

The critic reconstructed the full-tail polynomial representation, corrected
zero-index row, period-zero test, positivity, weighted inequality, scaling,
homogeneous leading-only counterexample and target-phase guard. Parent replay
passed 353 exact checks with a byte-identical receipt and six originals
preserved. The mixed fixture's large integer weights are not a primitive or
optimality claim. The critic inspected the checker but did not execute it;
the worker's self-criticism was not accepted as independent review.

Independent `/root/logarithmic_source_review` reviewed the two source contracts,
original report SHA-256
`3324fb0c56db9ebe29ae2d155f963d799d1418d9720c68ae71ba83f88bf03ade`.
Full responses are `/tmp/pi-m4-logarithmic-source-review-20261127.txt` and
`/tmp/pi-m4-logarithmic-source-focused-review-20261127.txt`.
**D: none. I1--I2: implemented and verified:** explicit positive word length
and late-start domains; reverse late-transfer identity and margin, distinct
from direct forward B4 use. Authoritative v2 SHA-256 is
`82e071fd0256c36287d4d1760542731039fc970ebdb371dde0658ddfbd241862`.
**Q: no blocking source-screen question; mathematical bridges remain open.**
Complexity does not imply full language, and point membership does not give
the required nontrivial embedding. Both full external proofs remain unaudited.

Parent and source reviewer inspected all six source PNGs and relevant local
types. All 18 original artifacts were preserved. Publisher theorem text was
retained separately; retrieval, date and rendering provenance remain caller
evidence. Both reviewers applied the two required full adversarial guides,
replacement procedure and relevant skills. Neither ran checkers, probes,
builds, extractors, services, mutations or delegation. No result supplies
covering, actual C_odd/V or M4 acceptance. Final changed-file review completed;
the fresh actual-seed research is outside the accepted mathematical scope.

Documentation (93 tracked Markdown files), process tests (38), working
whitespace and preservation checks passed. No Lean build was repeated for
this documentation-only checkpoint; no protected mathematical input changed.

Initial complete integration review by `/root/logarithmic_source_review`
examined the frozen six-path diff in
`/tmp/pi-m4-polynomial-source-review-20261127/`, SHA-256
`aaf3ac6d608e4598eaa603c843b611a2123322ae3ee3aef3c73f4c1c0141fb8a`.
Full response is `review-full.txt`. **D: none. I1: implemented and verified
in focused review:** state dist(theta*delta,Z)>E_N(w,theta) explicitly in the
roadmap, retaining that absence of a certificate does not prove covering.
**Q1--Q2: retained** as the coupled arithmetic and target/actual-selection
obligations. Source-domain and pointwise/embedding gaps remain explicit.
The reviewer independently reconstructed the mathematical integration,
verified all six production hashes and checked the authoritative report and
replay identities. The complete 39-evidence and 28-file preservation hash
inventories remain parent execution evidence; the reviewer inspected them
without independently recomputing every entry. No ongoing reset result was
adopted. Focused clarification review passed; full response is
`focused-review-full.txt` in the same packet. The repaired six-path diff has
SHA-256 `515d976f88f43cd6a7e93b498631db3fc88c8773a6182ddf1a67cc01b43d8eaa`,
and the diff-of-diffs has SHA-256
`8e876d114edffb433e765c756398ac3e4859599300f0575bc79ada9339c2731e`.
The reviewer verified the actual diff and all revised production hashes.
Documentation and whitespace reruns passed; process tests remained unaffected.
Subsequent edits record review outcomes only. The cycle has no remaining
defect or required improvement; its mathematical obligations remain open.

## Ordered reciprocity and exact affine updates — 2026-11-27 UTC

Baseline is `73dd5cae0f7799b35aa5c75bd7027b43360c899d`.
Independent `/root/generating_review` inspected the completed reset packet,
original report SHA-256
`24870f47aa46145999dcd0f3df2fd3f58522a98e20eed34bdf6a86cd61b774f5`.
Full initial and focused responses are
`/tmp/pi-m4-reciprocity-paper-review-20261127.txt` and
`/tmp/pi-m4-reciprocity-focused-review-20261127.txt`.
**D1--D2: repaired and verified:** the finite sum is defined beyond coprime
pairs; the collision requires odd q>1 and canonical inverse units.
**I1: implemented and verified:** replacements share the sum with each other,
without asserting agreement with the actual statistic. Authoritative v2 has
SHA-256 `8c1c0ffd96cc5889f96bc6501ebc515e37d759529455ca3776497d771746bd5a`.
**Q1--Q2: retained open:** actual-history selection and richer shifted-sum
consumers. The specified sign-rule failure does not settle those questions.

The reviewer reconstructed inversion, the modular lift/floor argument and
the even-numerator half-shift identity, and inspected every original artifact
hash. Parent replay passed 160 exact checks, identical receipt and five
preserved originals. Finite executions remain caller evidence; universal
identities are paper results. Original packets were not overwritten by fixes.

The separate affine packet's report SHA-256 is
`7c083ca4a3bc6884644b214cd71d1969c65954b2f7e84b02a717ef420d3da2fe`.
Parent reconstruction and unchanged-copy replay passed 78 exact checks,
with an identical receipt and seven original artifacts preserved, recorded
in `/tmp/pi-m4-affine-reciprocity-parent-20261127/replay.json`.
The parent opened the primary source and visually inspected printed p.389.
Its classical reciprocity statement is used; no full source-proof audit or
application of the general three-variable theorem is claimed. Independent
affine paper review by `/root/generating_review` completed; full response is
`/tmp/pi-m4-affine-reciprocity-paper-review-20261127.txt`.
**D/I: none. Q1: retained open:** control of the weighted correlation at the
actual initialized entries. The reviewer reconstructed reduction for every
positive g, endpoint cancellation, the bound, synthetic outputs and precision
lifts, both reciprocal formulas and raw/canonical parity. It inspected the
primary page and all six manifest-bound hashes. Executions remain caller
evidence. Final exact changed-file review completed as recorded below.

Both adversarial guides and the user-directed replacement procedure apply.
No new Lean declaration, audit, pin, dependency or trust assumption is added.
No calculation supplies actual C_odd/V or M4 acceptance. The new exact-function
recovery is outside this packet's accepted mathematical scope.

Documentation (93 tracked Markdown files), process tests (38) and working
whitespace passed. The 17 protected and 11 unrelated hashes are preserved.
No Lean build was repeated for this documentation-only checkpoint.

Full integration review by `/root/logarithmic_source_review` completed on
the frozen five-path diff, SHA-256
`53b14d4603b2bfe3e789247523f72a85437bfb62f06458804248cdbf5ab2078a`.
Packet `/tmp/pi-m4-ordered-affine-review-20261127/` retains `initial.diff`,
the 5-production/25-evidence manifest, preservation inventory and full
`review-full.txt` response. **D/I: none newly identified. Q1--Q2: retained
open:** actual initialized control and richer history-dependent consumers.
The earlier D1/D2/I1 repairs remain correctly integrated. The reviewer
reconstructed the mathematical arguments, inspected the primary page and
verified the actual diff, five production hashes and authoritative reports.
Complete evidence/preservation inventories remain parent execution evidence;
the reviewer did not independently recompute all entries. No checker, probe,
build, extractor, mutation, service or delegation occurred. No substantive
repair was required; subsequent changes record outcomes only. The review
cycle is complete, with its mathematical obligations unchanged.

## Finite algebraic and tail profiles — 2026-11-27 UTC

Baseline is `f09cf5d382d16078118f97659d5cceb67ed872ef`.
Independent `/root/generating_review` reviewed the complete worker packet and
parent extension, with full combined/focused response retained in
`/tmp/pi-m4-finite-profile-paper-review-20261127.txt`.
The original report SHA-256 is
`aaaf45bc62a7f2f22992a223e1f8a99dd3f3efa1e869a8f2b1c9f4fb8abf3699`;
the extension v1 is
`e987bb2baf3cebfa941b5e25d2dd8c513ee24e97496a1fdf83b1b1fa5e15fb67`.
Authoritative extension v2 is
`/tmp/pi-m4-tail-profile-zero-clarification-20261127/report-v2.md`, SHA-256
`47c47e0caa7e1b0bb7a3206b509cea324e26b79ff71b5c3af279494054644e37`.

**D1: repaired and verified:** the zero theorem annihilates the complete
algebraic remainder, including -sum c_(t,r)/(8x+r), not its first line alone.
**I1: implemented and verified:** the source supplement retains the already
read finite negative-power paragraphs omitted from the first capture.
**Q1: retained open:** avoidance does not produce a finite profile family.
No effective or parameter-uniform zero threshold is claimed. Fixed branches,
constant tail coefficients and finite families are retained throughout.

The critic reconstructed the recurrent graph and pole proofs, minimal
polynomial coefficient argument, F carries and weighted residue, Laplace
interchange/remainders, uncancelled pole, Puiseux comparison, complete sampled
residual and initialized lift. It checked both full reports/checkers, manifests,
receipts, source extracts and exact correction. All bound hashes matched.
Parent worker replay passed 492 checks with an identical receipt and five
preserved originals; 136 separate coefficient comparisons passed. These
executions remain caller evidence and do not certify the analytic arguments.

The source application after w=1/x and inversion for a pole was checked;
the full Newton--Puiseux proof was not audited. No external Lean theorem was
imported or new project theorem claimed. The reviewer applied AGENTS, the
replacement procedure, critic skill and both previously fully read adversarial
guides with unchanged hashes. No checker, probe, build, extractor, mutation,
service or delegation occurred. Production integration review completed as
recorded below; the ongoing language inquiry supplies no adopted result.

Full integration review by `/root/logarithmic_source_review` completed on
the frozen five-path diff, SHA-256
`d9195fc7aa7c492822f1dd0146bb428d27155bba0e2e1488f2641daedbff531d`.
Packet `/tmp/pi-m4-finite-profile-review-20261127/` retains `initial.diff`,
the 5-production/18-evidence manifest, preservation inventory and full
`review-full.txt`. **D/I: none newly identified. Q1: retained open:**
avoidance supplies no finite profile family. Earlier D1/I1 repairs remain
correctly integrated. The reviewer reconstructed both arguments and their
consumer, checked the source application and verified the actual diff,
five production hashes and authoritative reports. Complete artifact and
preservation inventories remain caller evidence, not an independently
recomputed inventory. No prohibited execution, mutation or service occurred.
Documentation (93), process tests (38), whitespace and preservation checks
passed. No unchanged Lean build was repeated. Subsequent edits record review
outcomes only; no substantive repair or further focused review was needed.
This diagnostic review cycle is complete; its V obligation remains open.

## Polynomial telescopes and integer-path cuts — 2026-11-27 UTC

Baseline is `7b7f83589bb3e9c85932a4a250460e1079b933b3`.
Independent `/root/generating_review` completed both paper reviews, with
the polynomial focused repair included. Full returned responses are retained
in `/tmp/pi-m4-polynomial-telescope-paper-review-20261127.txt` and
`/tmp/pi-m4-integer-path-cut-paper-review-20261127.txt`.

The polynomial original report has SHA-256
`0671f002789e7ecd05469028aae1594267a69dab8196d09db8ed0ae5c79ccf30`;
authoritative v2 is
`/tmp/pi-m4-language-consumer-clarification-20261127/report-v2.md`, SHA-256
`e15d546d3ad8203d4c9af55636b90064f78f8bbbb74abd4cc0964eb3511a2b12`.
**D1: repaired and verified:** the multiplicative sign factor equals 1,
rather than vanishing, under even carries. **I1: implemented and verified:**
the prospective integer-path contract explicitly starts at N>=1.
**Q1: retained open:** a symbolic actual-numerator separating certificate.
The reviewer reconstructed the branch-identity argument, affine/parity
obstruction, weighted boundary terms and geometric specialization, and
integer-path equivalence. It did not extend sampled equalities to intervals
or reject all analytic/automaton potentials.

The integer-cut report is
`/tmp/pi-m4-integer-path-cut-test-20261127/report-v1.md`, SHA-256
`46c21cbe72ebc43ed11de29d9321f03af948337833d7bbd5b17ab088e3a9214a`;
manifest SHA-256 is
`d4502a718e6d3866b1010fb5c578d0a7604687d6d318ab88ed6d1346094b07b1`.
**D/I: none. Q1: retained open:** the actual residual-window estimate.
The reviewer reconstructed strict-grid closure including integral coordinates,
integer-only increment redundancy, primitive width and sharp exact-cancellation
bounds, both open pair windows and modular resonances, the equal-envelope
parity corollary and both synthetic fixtures. It retained the distinction
between one projection and simultaneous/stronger constraints. All bound
original artifact hashes matched in both reviews.

Parent unchanged-copy replays passed 380 and 4,136 checks, with identical
receipts and preserved originals. The finite executions remain caller
evidence, not certification of universal paper arguments. The reviewer read
complete reports/checkers/receipts and the scoped clarification, applying
AGENTS, the replacement procedure, critic skill and both full adversarial
guides. It executed no checker, probe, build or extractor and made no change,
service call or delegation. No external theorem was needed.

Full five-path integration review by `/root/logarithmic_source_review`
completed on frozen diff SHA-256
`06c3a79e5486cf90b7db6e3294f89bd29fe0ace4d3f19097ad53e3a0f649d1f4`.
Packet `/tmp/pi-m4-polynomial-cuts-review-20261127/` retains `initial.diff`,
manifest, preservation inventory and full `review-full.txt` response.
**D/I: none newly identified. Q1: retained open:** the actual separating
estimate beyond every anchor. The earlier sign-factor/domain repairs remain
correctly integrated. The reviewer reconstructed both arguments and fixtures,
verified the actual diff byte for byte, and verified all 5 production,
22 evidence, 2 guide, 17 protected and 11 unrelated hashes. Caller executions
remain distinct from its read-only inspection; no prohibited execution,
mutation, service or delegation occurred.

Documentation (93), process tests (38), whitespace and preservation checks
passed. No unchanged Lean build was repeated. Subsequent edits record review
outcomes only; no substantive repair or focused review was needed. This
diagnostic review cycle is complete, with no M4 acceptance. The coupled-resonant
inquiry remains outside this packet's accepted mathematical scope.

## Coupled cycles and the failed order-scaled stencil — 2026-11-27 UTC

Baseline is `ed9c0d96679cf1ee4c197e8ca12be6074fa7d8d8`.
Independent `/root/generating_review` completed the coupled paper review;
its full response is
`/tmp/pi-m4-coupled-resonant-paper-review-20261127.txt`.
Report SHA-256 is
`55edc6090bf7f02bd39c99273412ae838451da1b31847f4a978850d2d845af60`;
manifest SHA-256 is
`7e73695d9714ba8fd6dc2eb19db8457737feba33243b0ec19a0c59cfdd6d3407`.
**D/I: none. Q1: retained open:** arbitrarily late incompatibility or
exclusion of the prescribed point from the common interval.

The reviewer reconstructed unique rounding, modular cancellation, balance
only for odd q>1, signed incidence and its integer cycle criterion, full
clique real intersection and the separate actual lattice lift. It checked
reflected endpoints, the synthetic positive cycle, the exact-A five-step
forcing certificate and archived index shift. It reconstructed the short
real solution, half-integer changed-entry fixture, and signed order30 at
q=765765 from its factorization. The finite certificate explains known
escape; it does not extend the arbitrary-late frontier.

The critic read the complete report/checker/fixed-anchor JSON/receipts and
verified all five bound artifact hashes. Parent unchanged-copy replay passed
6,889 checks, identical receipt and six preserved originals. These executions
and the earlier exhaustive grid census remain caller evidence. AGENTS,
the replacement procedure, critic skill and both full adversarial guides
were applied; unchanged retained guide readings were hash-verified. No
checker, probe, build, extractor, mutation, service or delegation occurred.
No external theorem was needed.

The extension packet's authoritative report is
`/tmp/pi-m4-actual-cycle-recovery-20261127/report-v2.md`, SHA-256
`aa7a30b30dea7173930dce8b2a046d6a11a687bec19a0a40daee1096fac2510d`.
Parent replay passed with an identical exact receipt and all eight originals
preserved. Its separate paper review by `/root/generating_review` completed;
full response is `/tmp/pi-m4-actual-cycle-paper-review-20261127.txt`.
**D/I: none. Q1: retained open:** other triangles, additional intermediate
constraints, an eventual variant allowing exceptional anchors, and actual
prescribed lattice exclusion. The finite falsifier rejects only the explicit
all-anchor stencil. The critic reconstructed the orders/indexing, strict
rounding and zero circulation, genuine common overlap and changed-entry
sampled lift. It verified v1/v2 and all manifest hashes, including the
separately recorded completion hash. The v2 hypothetical consumer retains
eventual q_N>1 from the archived denominator growth. The same guides and
read-only restrictions were applied; replay remains caller evidence.

Full integration review by `/root/logarithmic_source_review` completed on
the frozen five-path diff, SHA-256
`04a17f5e5a28f1095476910b50174d82b4a59db0d1082a86070ae634587b21c1`.
Packet `/tmp/pi-m4-coupled-cycle-review-20261127/` retains `initial.diff`,
manifest, preservation inventory and full `review-full.txt` response.
**D/I: none. Q1: retained open:** the arbitrary-late incompatibility or actual
lattice estimate, including eventual variants of the refuted all-anchor
stencil. The critic independently reconstructed both arguments and fixtures,
verified the current diff byte for byte, and verified all 5 production,
25 evidence, 2 guide, 17 protected and 11 unrelated hashes. No prohibited
execution, mutation, service or delegation occurred. Documentation (93),
process tests (38), whitespace and preservation checks passed. No unchanged
Lean build was repeated. Subsequent edits record outcomes only; no substantive
repair or focused review was needed. This diagnostic review cycle is complete.
The separate source inquiry supplies no adopted claim in this checkpoint.

## Finite-field conjugacy and its vanishing constant — 2026-11-27 UTC

Baseline `02efb999a5d24a8588cd120636590984d1f14079`. This five-path
documentation checkpoint adds an exact inverse-sum comparison, finite-field
conjugacy and a split-prime finite-logarithm identity in `m4-transform-phases.md`,
with plan/log/handoff/review updates. No Lean or protected interface changes.
V/M4 remain open; the new universal statements are paper mathematics.

The inverse-sum source packet received full separate review and a focused
comparability repair by `/root/generating_review`. The complete responses
are in `/tmp/pi-m4-bbp-sum-source-paper-review-20261127.txt`.
**D1: resolved:** `(log p)^A` is comparable to X, not asymptotically equal
to X. **I: none. Q1: retained open:** cancellation of the actual cumulative
phase across time. Authoritative v2 is
`/tmp/pi-m4-bbp-sum-source-clarification-20261127/report-v2.md`, SHA-256
`66ccc4a38f8c13eb0605524a3f7a4e6d7495c4ec66edef8f9722674a36cf53a5`.
The critic checked the exact objects, units, ranges and existential source
quantifiers; it inspected all five source page images and supplied context.
Parent unchanged-copy replay passed 3,612 checks with identical receipt and
15 original evidence files preserved. Full external proofs were not audited.

The finite-ring packet received full separate review and focused clarification
by `/root/generating_review`; complete responses are in
`/tmp/pi-m4-finite-ring-paper-review-20261127.txt`. **D: none. I1--I2:
resolved:** the real comparison explicitly uses the negative modular sign,
and B(t)=A(t) holds at every point outside A's pole set. Authoritative v2 is
`/tmp/pi-m4-finite-ring-clarification-20261127/report-v2.md`, SHA-256
`37c31e312c277b8f2ca9fdaa0d2c4f5e19653e42228e7c913db0727bef2cd074`.
The critic reconstructed all residue/support tables, boundary p=7, degrees,
finite-part recurrence, global extension bounds and source application.
All 13 manifest artifact hashes and four source page images were inspected.
Parent replay passed 618 checks with identical receipt and 15 originals
preserved. Deep conductor/Fourier proofs were not independently rebuilt.
**Q1: retained open:** selected short-prefix control. **Q2: addressed by
the separately reviewed extension below:** universal split-prime C(0)=0.
The original packet and its contemporaneous open question remain unchanged.

Independent `/root/finite_log_independent_review` completed the constant
review at 13:25:58 UTC. Complete response:
`/tmp/pi-m4-finite-log-paper-review-20261127.txt`. Report
`/tmp/pi-m4-finite-log-constant-20261127/report.md` has SHA-256
`24a1158d2b24a1fe5349d8380f51b4bf6462eb9da9136c5a11b1d9d62fbed5b3`.
**D/I: none. Q1: retained open:** the selected-prefix cancellation estimate.
The critic reconstructed the Laurent finite part, exact -1/128 root filter,
integer-polynomial four-term identity and both split classes modulo 8.
It verified every manifest-listed size/hash and read the full checker and
receipt. Parent replay passed the exact algebra and six previously declared
prime audits, with identical receipt and all five originals preserved.
The universal proof does not follow from these finite checks, and no
convergence of a p-adic infinite BBP series was assumed.

All reviewers used the current replacement procedure, critic skill and both
adversarial guides. They performed only read-only inspection and mathematics;
no checker/build/probe/extractor, mutation, service or delegation occurred.
Execution receipts remain caller evidence, not independent execution or Lean
verification. No actual digit/phase/orbit census was performed.

Full integration review by `/root/finite_log_independent_review` completed
at 13:33:13 UTC on the five-path diff SHA-256
`9bbef4398ffd8c460cbc7f6c2103473f834fece5c741900087a814581fb88315`.
Packet `/tmp/pi-m4-finite-field-review-20261127/` retains the initial and
revised diffs, manifests, preservation inventory, complete `review-full.txt`
and `review-focused.txt` responses. **D: none. I1: resolved:** the source's
normalized discrepancy is explicitly bounded below by a positive constant
depending on A. The focused review completed at 13:34:34 UTC, verifying
exactly that sentence change and the complete revised diff SHA-256
`e622d1f2b3024aebaa228443b760d425840eafb811cae35c177539c90ebf2961`.
**Q1: retained open:** actual selected-prefix cancellation. The critic
independently reconstructed the combined arguments, inspected all nine source
page images and verified every 5 production, 56 evidence, 2 guide, 17 protected
and 11 unrelated hash, plus the live exact diff. Documentation (93), process
tests (38), whitespace and preservation checks passed. Unchanged Lean was not
rebuilt. Subsequent edits record outcomes only. This paper/documentation
checkpoint's review is complete; V and M4 are not accepted.

## Restricted-prefix consumers and a fresh reset — 2026-11-27 UTC

Baseline `8938b680031fcb878481d915871eec734e6760dd`. Five documentation
paths extend the transform-phase owner and update plan/log/handoff/review.
The nonlinear-period reset is an inquiry only; no unfinished result is adopted.
No Lean, protected definition, pin or dependency changed; V/M4 remain open.

Independent `/root/generating_review` completed the original and focused
paper review at 13:39:50 UTC, within its 12-minute bound. Full response:
`/tmp/pi-m4-split-prefix-paper-review-20261127.txt`. **D: none. I1--I2:
resolved:** a uniform approximation margin is explicit, and residue
representatives change by multiples of p before division into angles.
Authoritative `/tmp/pi-m4-split-prefix-clarification-20261127/report-v3.md`
has SHA-256
`c4f312a9f3515c4095e58a5b533bb2c06a66b45213bdb80639d1aa16a92dd6fa`.
Original and intermediate v2 remain preserved; the original-to-v3 delta has
exactly these two clarifications. **Q1: retained open:** the selected time-sum
estimate; moving starts, growing degree, approximate rational functions and
collective cancellation remain outside the proved obstructions.

The critic reconstructed the local root counts, fixed-start finite-difference
and no-wrap argument, and actual residue-1/4 Taylor example in both split
classes. It checked all manifest-bound hashes, actual orbit/tail contracts,
checker source and caller receipts. Parent unchanged-copy replay passed 937
exact algebra checks with identical output and five preserved originals.
Finite checks do not prove the universal arguments. Both adversarial guides,
critic skill and current replacement procedure governed read-only criticism;
no execution, mutation, service or delegation occurred.

Full integration review by `/root/finite_log_independent_review` completed
at 13:45:26 UTC on diff SHA-256
`64d84d470eb5819ff7751bfb681eb171c7494118f2848520b20fecdec5dcc430`.
Packet `/tmp/pi-m4-restricted-prefix-review-20261127/` retains the frozen
diff, manifest, preservation inventory and complete `review-full.txt` response.
**D/I: none additional. Q1: retained open:** the actual selected time-sum
estimate, with all stated exceptions intact. The critic independently
reconstructed the arguments, checked live/frozen diff equality and all 5
production, 16 evidence, 2 guide, 17 protected and 11 unrelated hashes.
Documentation (93), process tests (38), whitespace and preservation checks
passed. No unchanged Lean build was repeated. Subsequent edits record outcomes
only; no substantive fix was needed. This checkpoint's review is complete,
with V/M4 still open and the nonlinear-period inquiry excluded.

## Quadratic-period enclosures and their cost — 2026-11-27 UTC

Baseline `fa00e24728bda3d391c16f8cf9dc6f4018e395ef`. The mathematical
owner is `m4-shared-residuals.md`, with plan/log/handoff/review updates.
No Lean, audit, pin or dependency changes; V/M4 remain open.

Independent `/root/generating_review` completed the reset packet's original
and focused review at 13:54:39 UTC, within its 15-minute bound. Full response:
`/tmp/pi-m4-quadratic-reset-paper-review-20261127.txt`. **D: none. I1--I2:
resolved:** theta_n=fract(S_n)=y_(n+1) preserves the recurrence offset, and
Cauchy square/convolution are distinguished from termwise squaring.
Authoritative report
`/tmp/pi-m4-quadratic-reset-clarification-20261127/report-v2.md` has SHA-256
`caf7a89f2798b8be3bc687d24836ba6b02e21bb340843eeaa7a532d61167ad37`.
Its delta contains only those clarifications; the original is preserved.

**Q1: retained open:** actual enclosure placement outside Z+C_w at selected
late scales. **Q2: retained open:** varying primitive quadratic costs and
possible factorization. The critic reconstructed the dilogarithm grouping,
sign, exact positive-kernel tail bound, equal-cutoff comparison, fresh-prime
cost and mixed cancellation. It checked the avoiding companion's normalization
and lost hypotheses, full checker/receipts and all bound hashes. The archived
source assessment was used as supplied context, not newly audited in full.
Parent unchanged-copy replay passed with identical receipt and all four
originals preserved. It includes one structural p=17 valuation fixture,
not a prime/digit/phase census; finite checks do not prove universal claims.
Both adversarial guides, critic skill and replacement procedure governed
read-only review. No execution, mutation, service or delegation occurred.
The primitive-cost inquiry then received separate criticism as follows.

Independent `/root/generating_review` completed its original and focused
cost review at 14:06:20 UTC. Full response:
`/tmp/pi-m4-primitive-quadratic-paper-review-20261127.txt`. **D: none. I1:
resolved:** branch selection distinguishes Q_prim'(x), x=16^s*pi, from
the normalized derivative at pi. Authoritative
`/tmp/pi-m4-primitive-quadratic-clarification-20261127/report-v2.md` has
SHA-256 `1df903ef7b080617df1a982a0649d97280ac4e475875a386dc026cea112d6a11`.
The critic reconstructed every valuation case, primitive content, W_m=0,
synthetic attainment, discriminant and normalized error formulas. **Q1--Q2:
retained open:** coupled accuracy/height and actual forbidden-set placement.
Parent replay passed all synthetic local cases, 16 normalization identities
and four zero-residual branch checks, with identical receipt and four preserved
originals. Fixed-modulus PNT was used as archived context, not re-audited.
Factorization and production integration were excluded from that paper review.

Independent `/root/finite_log_independent_review` completed the parent-generated
root-parametrization review at 14:06:23 UTC. Full response:
`/tmp/pi-m4-quadratic-root-paper-review-20261127.txt`. Sealed report
`/tmp/pi-m4-quadratic-root-consumer-20261127/report.md` has SHA-256
`fe3d28e07306711c245d4466c5f0098ee4b65a53993afa03c94491d5d6c90665`.
**D/I: none. Q1: retained open:** joint coefficient/root height, residual and
placement. The critic reconstructed the projective pair, second root,
positive-branch signs, zero-root boundary and residual factorization. It
verified all four manifest-bound hashes and inspected the caller's 96 exact
rational fixtures, including the 32 positive-branch and 16 zero-boundary
cases. No actual BBP prefix, digit or phase was evaluated in that test.
The independent mathematical assessment does not constitute independent
execution or a proof of the cost packet it used only as motivation.

All three review passes used both guides and the replacement procedure with
read-only tools; original and repaired packets remain preserved.

Full combined integration review by `/root/finite_log_independent_review`
completed at 14:17:20 UTC on the five-path diff SHA-256
`fbfeba5ea7f93a0a69f30f9329d3f5c804bd6247c04f67319d820f993817ed9b`.
Packet `/tmp/pi-m4-quadratic-family-review-20261127/` retains the frozen
diff, manifest, preservation inventory and complete `review-full.txt` response.
**D/I: none additional. Q1--Q2: retained open:** coupled accuracy/complete
height and actual forbidden-set placement. The critic independently reconstructed
all three arguments and verified the live exact diff, all 5 production,
30 evidence, 3 archived-context, 2 guide, 17 protected and 11 unrelated hashes.
Documentation (93), process tests (38), whitespace and preservation checks
passed. Unchanged Lean was not rebuilt. Subsequent edits record outcomes only;
no substantive repair was required. This checkpoint's review is complete,
with V/M4 open. The qualitative-dynamics inquiry contributes only its
scope/start record here, not an adopted source theorem or mathematical transfer.

## Qualitative density consumer and prime-7 transfer — 2026-11-27 UTC

Paper packet `/tmp/pi-m4-higher-rank-consumer-20261127/` completed at
14:20:18 UTC within its 20-minute bound. Its report has SHA-256
`3a69216322b811cb8783f2181855679103631fae03e0fc9a5acdc9e70b2f98a8`;
manifest SHA-256
`ff35122f7cfb5cee15e21d2c3cfc0d5ac06173cf2bf2e79a87bb4aee78a4dcef`.
It supplies a conditional consumer R7 implies V and tests the actual
prime-7 transfer without dropping its intervening block or canonical floors.
R7 and arbitrary late-index real matching remain unproved.

Independent `/root/generating_review` began at 14:24:12 and completed at
14:27:37 UTC within its 15-minute bound. Full returned response is
`/tmp/pi-m4-higher-rank-paper-review-20261127.txt`. **D/I: none. Q1: retained
open:** the complete late-index real matching estimate, with a witness m
allowed to depend on k and required to be arbitrarily late. The critic
reconstructed the infinite closed-set consumer, including rational-only
limit sets, the finite-K expansion contradiction, matching quantifiers and
residue-class reduction, all p7 block/floor/tail identities, and the exact
limsup obstruction to the naive common-index match.

Parent and critic read and visually inspected the primary scan's printed
pages 47--48: Furstenberg Definition IV.1 and Theorem IV.1. Earlier source
dependencies, including Proposition IV.1, were not fully audited. The
archived alternate-state and prime-defect results remain retained paper
inputs. All ten manifest-bound artifact hashes matched. Parent replay of
an unchanged checker copy passed 35 exact checks, exit 0, identical receipt
and eleven original packet files preserved; replay record
`/tmp/pi-m4-higher-rank-parent-replay-20261127/replay.json` has SHA-256
`d4a43f9237b5667f6a77b705bd88279adac60367cd2bec4abfc72a11a97846a9`.
The one p=7,k=1 fixture and finite algebra checks do not prove the infinite
claims. The critic inspected these as caller execution evidence, performed
no execution or mutation, contacted no service and did not delegate.

The critic used AGENTS, the replacement procedure, pi-argument-critic and
both adversarial guides, verified unchanged. Production integration and
the index-rule follow-up were excluded from this paper review. Full
integration review is pending; no Lean or M4 acceptance is claimed.

The off-index packet `/tmp/pi-m4-off-index-matching-20261127/` completed
at 14:35:15 UTC. Report SHA-256:
`7f453e32792f2627f0a489e5fc334f9e154540747f34e020eff86ce77b4dcf33`;
manifest SHA-256:
`511bef813c7ca5ef5addd2316556fb5089061f2771d5f202b0e49efa0a7ead7d`.
Independent `/root/finite_log_independent_review` began at 14:36:26 and
completed at 14:40:42 UTC, within its 12-minute bound. Full response:
`/tmp/pi-m4-off-index-paper-review-20261127.txt`. **D/I: none. Q1: retained
open:** the real matching estimate at selected returns to each first-coordinate
cluster point. The critic reconstructed both uniform-rule limsup bounds,
all sign/scale and block/floor identities, the fiber quantifiers, and the
P={7} model's applicability. It checked directly that the archived period
interval permits a nondense target different from pi, and verified the
loss of exact defect values under a nonzero period shift.

All four manifest-bound hashes and the prerequisite report matched. Parent
unchanged-copy replay passed 43 exact checks, exit 0, identical receipt and
five preserved originals; replay SHA-256
`bfb80509152e6b68c8bef047f6cc474eac1b324dccee1c4602d0c9fafd46681f`.
Those are caller execution evidence. The critic used both guides and the
replacement procedure with read-only inspection, no execution, mutation,
service or delegation. The full Furstenberg proof and infinite moment
construction were retained inputs, not freshly audited. Integration and
the separate exact-structure reset were excluded; V/M4 remain open.

The exact-coefficient packet completed at 14:38:59 UTC. Parent found a
scope-label error in its zero-seed algebra fixtures and requested an immutable
repair. Authoritative report
`/tmp/pi-m4-exact-structure-clarification-20261127/report.md` has SHA-256
`9a2d83c8d95ee3a8c3399be211d533f03ce420e416958d71dd25c512b2129c38`;
manifest SHA-256
`bdf7545571a58c6719c6068a1f14a6ef67062cf3bba39509af62162a68e63363`.
The repair removes only the zero seed and corrects the evidence count/label;
the original report, checker, receipt and completion remain preserved.

Independent `/root/finite_log_independent_review` began at 14:41:35 and
completed at 14:44:32 UTC within its 12-minute bound, inspecting both original
and corrected packets. Full response:
`/tmp/pi-m4-exact-structure-paper-review-20261127.txt`. **D1: resolved:**
the original blanket synthetic/no-actual-sampling label was inaccurate,
although the actual-prefix algebra fixtures were not a digit census. The
corrected checker removes 23 iterations times three tests and records
2,769 checks. **I: none. Q1: retained open:** no avoidance-to-small-residual
implication is supplied for the actual initialized sequence. The critic
reconstructed the coefficient identity, operator and carry algebra, primitive
content argument, universal carry-pair gap, actual limsup and both all-time
comparison trajectories with their explicit lost hypotheses.

The Bezout conclusion uses a full integer-polynomial certificate, not the
sampled gcd checks. The critic inspected its Euclidean/convolution source;
parent execution verified it. All five original and six repaired file hashes
matched. Parent unchanged-copy replay passed 2,769 checks, exit 0, identical
receipt and preservation of all eleven files; replay SHA-256
`24acf205aae9ff0daba98f50f54096f5983083a4b34792db3f00ca5fc0da5861`.
Both guides and the replacement procedure governed read-only review. No
checker, probe, build, extractor, mutation, service or delegation occurred.
Established tail facts, irrationality and elementary pi bounds remain
inputs; no Lean certification is claimed. Production integration was
excluded and remains pending for the combined six-path checkpoint.

Full combined integration review by `/root/generating_review` began at
14:47:40 and completed at 14:52:34 UTC, within its 15-minute bound.
Packet `/tmp/pi-m4-density-carry-review-20261127/` retains the complete
`review-full.txt` response, initial/focused/revised diffs and manifests.
Baseline: `fb800d8d599295c0cb76d3d865eab3516b47e894`.
Initial diff SHA-256:
`35c8dd47a67bec580e6dd699fc21e8b664244b0526252bec0b8c4d2bba44fd80`.
Revised diff SHA-256:
`24b73cbfede6e73196284f7c54c8629e794f0ec1ddfc6107af77e9dc70d7c7a0`.
**D1: remains resolved. I1: resolved:** the floor terms are an integer
contribution, not necessarily floor(R_sigma), because the remaining
fractional-part combination need not be canonical. **Q1--Q2: retained
open:** real matching/return selection and avoidance-to-small-residual.
No new mathematical defect was found.

The critic reconstructed all three integrated arguments and verified the
live baseline/diffs and all 83 bound files: six production, 44 evidence,
three context, two guides, 17 protected and 11 unrelated. The index was
empty. Source-proof and infinite-model limits remain explicit; all replay
and repository check results are caller execution evidence. Documentation
(93), process tests (38), whitespace and preservation checks passed; unchanged
Lean was not rebuilt. Subsequent edits record review outcomes only. Later
source research was excluded. V/M4 remain open.

## Rational recurrence source boundary — 2026-11-27 UTC

Packet `/tmp/pi-m4-recurrence-source-consumer-20261127/` completed at
14:52:51 UTC, within the 14:48:26--15:08:26 bound. Report SHA-256
`4d0926e7e1703f5cdbbe3e3176df6eb0b2b162e185d6db35f7c8fb7178fbc19b`;
manifest SHA-256
`bc526400cabe39846db830b98bcc8e6b5b6da29aa472a9d1d4b136f62a06dbee`.
Only Luca's publisher abstract and metadata were inspected; full theorem
retrieval failed, so no complete source contract/application is claimed.

Independent `/root/finite_log_independent_review` began at 14:57:30 and
completed at 14:58:56 UTC within an eight-minute bound. Full response:
`/tmp/pi-m4-recurrence-source-paper-review-20261127.txt`. **D/I: none.
Q1: retained open:** actual numerator placement. The critic reconstructed
the recurrence shift, the prime-support and height comparisons, and the
finite-prime-support observation for constant-coefficient recurrences. It
verified all four manifest-bound hashes and inspected the relevant retained
publisher results, XML and retrieval records. The full theorem's definitions
and proof remain uninspected; the prior denominator theorem is a supplied
reviewed input, not freshly source-audited. No checker was needed.

Both guides, critic skill and replacement procedure governed read-only
review, with no execution, mutation, service or delegation. No Lean proof
or literature-wide impossibility result is claimed. Production integration
remains pending; the separate nonlocal-avoidance reset is excluded.

## Rational automaton telescope boundary — 2026-11-27 UTC

Original packet `/tmp/pi-m4-nonlocal-avoidance-reset-20261127/` completed
at 15:15:29 UTC within its 15:00:53--15:20:53 bound. Report SHA-256
`f1ddeb065840b1759f186977216d7c22a5fd3a9baa97135926c889925b677abd`;
manifest SHA-256
`b034087fd281999a7bbcc0b30e3b150e227caaa56106ee54d845cf68ae95cc47`.
Parent unchanged-copy replay passed with identical evidence and five
originals preserved; replay SHA-256
`4b0feaccbc12b2ef827aa89014ec97fbc24d5752f62baa69ed40105415e205d3`.
The graph counts, translation differences and free-entry telescopes are
finite caller execution evidence, not a proof of the classification.

Independent `/root/generating_review` began at 15:19:19 and completed
at 15:21:31 UTC within a twelve-minute bound. Full original and focused
responses are captured in
`/tmp/pi-m4-automaton-telescope-paper-review-20261127.txt`.
**D: none. I1: resolved after clarification:** the full reward sum retains
the state endpoints and C, treats C=0 separately, and obtains the N=0
identity directly from the recurrence rather than extending the late
certificate premise. **Q1: retained open:** a new restriction on the
actual initialized path's discounted sum or boundary.

The authoritative immutable clarification is
`/tmp/pi-m4-automaton-telescope-clarification-20261127/report-v2.md`, SHA-256
`d7dd1f16e1470c2e501f68fcfa75454468ef851431eb6e9a474fcd9b44fce50b`;
exact-delta SHA-256
`bba0650ba1f496bd9984417885dd63e7996ddaee6ede8ff74e9fb87d44327519`;
manifest SHA-256
`19a331d34cd778e4e7d522559a784ecb04fb6ef79bb1e3a1880e92082d89655e`.
Focused review ran 15:22:27--15:22:31 UTC within six minutes, inspected
the full delta and surrounding argument, and resolved I1 without new D/I.
All five original files were unchanged; no checker rerun was needed.

The critic reconstructed the rational identity extension, pole-set and
degree arguments, time-slope equations, prefix propagation, inner-cylinder
index/margin and all period normalizations. It read the complete report,
checker, evidence, completion and parent replay, actual Lean contracts and
relevant archived bridge. Both adversarial guides were read in full, with
hashes `798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c`
and `c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b`.
AGENTS, replacement procedure and critic skill governed read-only review.
No checker, probe, build, mutation, service or delegation occurred. Broader
certificate classes and the subsequent inequality inquiry were excluded.
No Lean proof or M4 acceptance is claimed; integration review is pending.

Full six-path integration review by `/root/finite_log_independent_review`
ran 15:39:55--15:42:38 UTC within twelve minutes. Packet
`/tmp/pi-m4-boundary-source-review-20261127/` retains full and focused
responses in `review-full.txt` and `review-focused.txt`, frozen files,
diffs and manifests. Baseline
`d78b31e70a254bf90f192e676f14c79c0e713010`; original diff SHA-256
`69d95a77b27c89153cf0cb3d4ad07f326ce851a4e59914bce0805095fb9457b3`;
revised diff SHA-256
`4dcda5ed149faa3b17767960bb544927c31614bd475bbb1a9e37aa74ec62a658`.
**D: none. I1: remains resolved. I2: resolved after focused clarification:**
scalar v_s may contain A, for example v_s=A; only phase/entry dependence
is removed. The arbitrary scalar boundary supplies no new initialized
constraint. **Q1--Q2: retained open:** selected-path restriction and
source-consumer numerator placement.

The authoritative paper is now
`/tmp/pi-m4-automaton-scalar-boundary-clarification-20261127/report-v3.md`,
SHA-256 `30360e8fee4309e126cc39e336d7a55249d409c4d98fd519a36cfe1de5da7bff`.
Focused review ran 15:43:42--15:44:01 UTC within six minutes, inspected both
complete deltas and surrounding arguments, and found no new defect or scope
drift. It verified all 62 revised-manifest files: six production, 23 evidence,
three context, two guides, 17 protected and 11 unrelated. Original artifacts,
mathematics, checker and counts were unchanged. Manifest-v2 SHA-256
`4f8776506e87745e2be08a1d1032452d73b3636a4a82380c35ca07149dd12f2f`.

The full review reconstructed both arguments rather than inheriting their
verdicts. Both previously fully read guides, critic skill and replacement
procedure remained applicable and unchanged. Repository and replay checks
are caller evidence; no reviewer execution, mutation, service or delegation
occurred. Documentation (93), process tests (38), whitespace and preservation
checks passed; unchanged Lean was not rebuilt. Source-proof and denominator
input limits remain explicit. Subsequent edits record review outcomes only;
the unfinished inequality research is excluded. V/M4 remain open.

## Zero-entry quadratic inequality — 2026-11-27 UTC

Worker packet `/tmp/pi-m4-zero-entry-inequality-20261127/` completed at
15:44:58 UTC within its 15:32:01--15:52:01 bound. Original report SHA-256
`b6a5a9c9a49dace0cf9626fe2d71e5db8e9174fa91753dfc283d79068c1bb439`;
manifest SHA-256
`42f41b18a9796a25d242550beecfc1a132d3ec5d87123a33497da1b41435cd09`.
Parent unchanged-copy replay passed, with identical evidence and five original
files preserved; replay SHA-256
`549cdd0ae07060e864471908aeb4b4ec6902dece3968b3c24260fe23e9b33925`.
Finite counts are 192 synthetic branches, 384 drift identities, twelve formal
tail steps, ten comparison steps, 64 synthetic phases and seven boundary
assertions. No actual orbit or symbolic-ceiling value was computed.

Independent `/root/generating_review` ran 15:46:29--15:48:57 UTC within ten
minutes. Complete response:
`/tmp/pi-m4-zero-entry-inequality-paper-review-20261127.txt`.
**D: none. I1: resolved:** explicitly restrict finite/infinite telescopes
to N>=1, the domain where the quantities are defined. The immutable repair
`/tmp/pi-m4-zero-entry-domain-clarification-20261127/report-v2.md` has SHA-256
`2e2ea7e0b5bb91b711776cd555610a98896f2350636f9236b04a142e35e25532`;
delta SHA-256
`6a0545239dfd39365d8a55e622f859d81d39f65751f67fc5e104ff57e577fac2`;
manifest SHA-256
`a39a35bcf94d31074956ab9700c69788f53b355f333ff340f91a9f339990c98f`.
The critic separately inspected the entire repair during the full review;
formulas, checker and original artifacts were unchanged.
**Q1: retained open:** actual late boundary and low-even-branch contribution.

The critic reconstructed both drift identities, reference/countermodel cells,
all constants, the arbitrary-threshold boundary, and the near-zero family with
its m+1 carry threshold and explicit lost hypotheses. Both previously fully
read adversarial guides, critic skill and replacement procedure applied with
unchanged hashes. It inspected source and caller receipts without executing
checks, builds or probes, changing files, contacting services or delegating.
No external source theorem was required. Universal arguments remain paper
mathematics; full production integration is pending. C_odd/V/M4 remain open.

## Phase Hankel capacity test — 2026-11-27 UTC

Packet `/tmp/pi-m4-joint-structure-discovery-20261127/` completed at
15:56:53 UTC within its 15:40:47--16:00:47 bound. Original report SHA-256
`9519e2315f293668bbb834ca91ee31b731856bd7c7fd8aba204263d602743abb`;
SHA256SUMS hash
`506fdfc303051b7111ec6021382cd03793943aeabc1367600eba0d3b729b2359`.
Parent replay changed only the hardcoded receipt destination, passed sixteen
synthetic fixtures with identical receipt and five originals preserved;
replay SHA-256
`6eaa7cc143e3545bb29ce8594e1d519ad31806d9626b20ae0e815f719dd2a236`.
The exact destination-only delta is retained; this was not an unchanged copy.
The worker's pre-seal N=11 to N=12 fixture correction retained the condition
that the fixed prime 89 not divide the local denominator lcm.

Independent `/root/finite_log_independent_review` ran 15:58:13--16:01:06 UTC
within ten minutes. Full response:
`/tmp/pi-m4-hankel-capacity-paper-review-20261127.txt`.
**D: none. I1: resolved:** the determinant is affine in the old state with
its carry block fixed; no global affinity across changing canonical cells
is asserted. Authoritative immutable report
`/tmp/pi-m4-hankel-fixed-carry-clarification-20261127/report-v2.md` has SHA-256
`b8560c9e0492d40b033e9f9590a0b8c3b41851acf4cdb6c026f4e6d1100377a5`;
manifest SHA-256
`f058573e582191da78fa6a37ee31a9f209c19ec5b7a9af4e0149e3cd01925bfc`.
The critic separately inspected the full repair during the original review.
**Q1--Q2: retained open:** nonvanishing/subquadratic global denominator growth,
and actual-history quadratic decay. Old-prime exponent one requires the
stated valuation -1; it is not a global height result.

The critic reconstructed the rank-one formula, denominator bounds, bordered
matrix, circulant determinant, exact-A perturbation and carry stability. It
retained the countertest's varying entries and very large starting indices,
and the loss of the actual denominator. Both guides, critic skill and
replacement procedure were applied with unchanged hashes. Checks are caller
evidence; no reviewer checker/probe/build/extractor execution, mutation,
service or delegation occurred. Universal paper arguments are not kernel
proofs. Production integration and the linear-horizon follow-up were excluded;
V/M4 remain open.

The linear-horizon packet `/tmp/pi-m4-hankel-linear-horizon-20261127/`
completed at 16:06:08 UTC within its 16:00:00--16:15:00 bound. Report SHA-256
`bc6152079568b293c3996643397b8d427c4baf92e89302da1c589a9c602e4fc1`;
SHA256SUMS hash
`ca843cc764426f991cdef22d32086b413c8053ef97a4d5942d559631d10f7f83`.
Parent replay changed only the receipt destination and passed thirteen
synthetic fixtures with identical receipt and five originals preserved;
replay SHA-256
`cb91bdd2e3a15e11df896710011c99093facaab45183f39cbbb5e54c584e9b76`.
The seven matrix, three coprime-interval and three forced-block fixtures
use synthetic denominators, explicitly not actual Q_N values.

Independent `/root/generating_review` ran 16:07:05--16:09:24 UTC within
ten minutes. Complete response:
`/tmp/pi-m4-hankel-linear-horizon-paper-review-20261127.txt`.
**D/I: none. Q1--Q2: retained open:** actual-history decay and the complete
arithmetic contract. The construction does not supply nonzero actual
determinants with small full denominators or refute the combined conditional
consumer. The prior PNT-dependent denominator rate remains a retained paper
input, not a freshly audited source proof or Lean result.

The critic reconstructed the inverse norm, tail index and bound, two-choice
coprime count, exact reduced denominator, changed numerator, canonical cell
stability before matrix perturbation, strict singular-value bound and eventual
threshold. It verified all original and replay artifacts, including the
destination-only copy delta. Both guides, critic skill and replacement procedure
were applied with unchanged hashes. Caller checks were inspected without
execution; no mutation, service or delegation occurred. Universal asymptotic
claims remain paper mathematics. Production integration is pending; V/M4 open.

Full combined integration review by `/root/finite_log_independent_review`
ran 16:12:10--16:15:24 UTC within fifteen minutes. Complete response and
frozen scope are retained in `/tmp/pi-m4-inequality-hankel-review-20261127/`.
Baseline `dace798dd2c1fd77a766f89b063629afb9125b7e`; exact diff SHA-256
`b202c039f9ef38a9c3838c4130c2138aed64ee303a57b0a6036a888a0d403ae4`;
manifest SHA-256
`d5a7979aeef57c167d7bf22751787e0bff43049f6a3117a32f4ceb2846da73be`.
**D: none. Historical I items: remain resolved; no new improvements.**
**Q1--Q3: retained open:** actual late boundary/low-even contribution,
nonvanishing and complete subquadratic determinant-denominator growth, and
actual-history decay. No comparison result refutes the stronger conditional
contract or supplies actual visitation.

The critic reconstructed all three integrated arguments and checked the exact
live/frozen diff and all 79 bound files: six production, forty evidence, three
context, two guides, 17 protected and 11 unrelated. Both guides and the
replacement procedure remained applicable and unchanged. Replay scopes and
counts were verified as caller evidence; no reviewer execution, mutation,
service or delegation occurred. Documentation (93), process tests (38),
whitespace and preservation checks passed; unchanged Lean was not rebuilt.
The prior denominator asymptotic remains a paper input. Subsequent edits
record outcomes and research-start metadata only. The unfinished numerator
inquiry was excluded; C_odd/V/M4 remain open.

## Rational resets and holonomic source boundary — 2026-11-27 UTC

The reset packet `/tmp/pi-m4-selected-numerator-discovery-20261127/`
completed at 16:26:43 UTC within its 16:09:14--16:29:14 bound. Report
SHA-256 `f2fb793270b5182fe414d7f7a41e7fc37ba7a7969e8bf46296d8f9f9aaa699b0`;
SHA256SUMS hash
`91fcd8f064881599f31677f32112a7ef53dc2fac0f4ea2e5993fc985b65a93ed`.
Parent unchanged-copy replay passed 80 synthetic checks (63 conjugacies and
17 coefficient checks), with identical receipt and five originals preserved;
replay SHA-256
`d9063f2603a3ce9547b41f43c057d067ade064e1eff0731b92769ee0536b3fd3`.

Independent `/root/generating_review` ran 16:28:12--16:30:20 UTC within ten
minutes. Complete response:
`/tmp/pi-m4-reset-drift-paper-review-20261127.txt`.
**D/I: none. Q1: retained open:** actual signed o(N^(-2)) returns with
witnesses for every scale c>0. **Q2: retained open:** moving-center signed
residual placement. Rounding gives an upper error bound tending to 1/2,
not a lower bound or shrinking estimate. The critic reconstructed the
reset limit, R-to-V implication with the orbit offset, and the two distinct
measure arguments. Generic visitation fails to imply R; R is not refuted
for pi. Ancestry/gauge preliminaries were not adopted as new results.

The source packet `/tmp/pi-m4-holonomic-source-check-20261127/` completed
at 16:25:04 UTC within its 16:22:09--16:27:09 assessment bound, after a
preliminary three-query screen. Report SHA-256
`d8b222d167143140e1196e21df69738c238a5d82eeff8693f402d6f4fed710a8`;
SHA256SUMS hash
`15032bd8712ce8280085d34cd776ee4d51cd54360a579550d6ac46993e1c4f70`
binds nine files, including the full PDF and printed-page 19--20 text/images.
The caller used the existing Swift renderer after unavailable extraction
tools; nothing was installed. The full source proof was not audited.

Independent `/root/finite_log_independent_review` ran
16:25:47--16:27:21 UTC within six minutes. Complete response:
`/tmp/pi-m4-holonomic-source-paper-review-20261127.txt`.
**D/I: none. Q1: retained open:** an applicable integer-index exponential-phase
result or separate transfer. The critic read the retained text and images,
verified all nine artifacts and reconstructed the applicability mismatch.
The narrow rejection neither certifies all printed theorems nor makes a
literature-wide impossibility claim.

Both critics applied the unchanged replacement procedure, pi-argument-critic
and both fully read adversarial guides. They inspected caller execution
receipts without running checks, probes, builds or extraction, changing files,
contacting services or delegating. All universal arguments remain paper
mathematics. Production integration is pending; V/M4 remain open.

Full integration review by `/root/finite_log_independent_review` ran
16:40:24--16:42:46 UTC within twelve minutes. Complete response and frozen
scope are retained in `/tmp/pi-m4-reset-source-review-20261127/`.
Baseline `0a213cc0588dbd2fc0bf0eae28c13451e2286a12`; exact diff SHA-256
`c300ed8e30a9e501b62f8c1050ad53819f2594a4ec1c20e4026655b49bfcd2f0`;
manifest SHA-256
`9718a11bb83ee62c3d0fece332125b9d5f85de935e8b6d1816debeb8a3d3ec2c`.
**D/I: none. Q1--Q3: retained open:** actual quantified fine returns,
moving-center signed residuals, and an applicable exponential-phase result.
The critic reconstructed both integrated arguments and verified the exact
live/frozen diff and all 59 bound files: five production, 21 evidence,
three context, two guides, 17 protected and 11 unrelated. All review-cycle
findings remain open mathematical inputs, not accepted visitation premises.

Both guides, critic skill and replacement procedure were applied unchanged.
Documentation (93), process tests (38), whitespace and preservation checks
passed as caller evidence. No reviewer execution, mutation, service or
delegation occurred; unchanged Lean was not rebuilt. The full source proof
remains unaudited. Subsequent production edits record outcomes only; fresh
discovery metadata contains no adopted mathematics. V/M4 remain open.

## Initialized multiplicative history test — 2026-11-27 UTC

The short inconclusive packet `/tmp/pi-m4-history-interaction-reset-20261127/`
completed 16:54:07 UTC within its 16:39:12--16:59:12 bound. Report SHA-256
`32ce6b2a06e95ba81a1487d7d6af0f584eff78bdb37cd8ee7b49135023750727`;
manifest SHA-256
`fdc40c2cda42e57b7361fd4efc003feb6b521797102f30b23bc8d29f1a4afd69`.
Parent unchanged-copy replay SHA-256
`5196e390ea718f8431083b8251fe2c03166f077dfdf14f83b3d69b1f907145c3`
records exit 0, identical receipt and four originals preserved: 54 local
identities, 18 first steps, 36 products, 54 history monomials, three unit
checks, one initial coefficient and four synthetic sign pairs. These finite
algebra checks contain no actual future phase census.

Independent `/root/generating_review` ran 16:55:09--16:56:35 UTC within six
minutes. Complete response:
`/tmp/pi-m4-history-interaction-paper-review-20261127.txt`.
**D/I: none. Q1: retained open:** an independently controlled actual signed
history term beyond the endpoint. The critic reconstructed the complete
product domain (zero final endpoint allowed), initial factor, lift sign and
raw-floor relation. Sine at an integer is defined and zero, so its sign
cannot encode parity there. The result concerns only this failed candidate;
it does not exclude all products or algebraic-norm methods.

Both fully read guides, critic skill and replacement procedure applied with
unchanged hashes. The critic verified the four originals and parent replay,
inspecting caller execution without running checks, probes or builds,
mutating files, using services or delegating. No source theorem or Lean proof
was invoked. Production integration remains pending; V/M4 remain open.

## Rational-base source transfer — 2026-11-27 UTC

Packet `/tmp/pi-m4-rational-base-connection-20261127/` completed at
17:02:24 UTC within its 16:54:25--17:14:25 bound. Report SHA-256
`41ae15b9940680d0dea843ae2c1ca6231aba1aba05faec9c54df14f9febac1b7`;
manifest SHA-256
`95d6e87d8dc710840cc0fae1093085ffff4540aac2fc9a493fb0ff5da4212db5`.
Parent unchanged-copy replay SHA-256
`8e05c1763fb26750a92be71212df382d85ed3c561706f92661d5650234f89d57`
records exit 0, 31 checks and 23 preserved top-level originals. The original
packet has no saved stdout, so no receipt byte-identity comparison is claimed.
The retained DM source extract has SHA-256
`c46dc84bbc189eb340761b644f99a374784acfcebc270e54eb67929a78020d28`.

Independent `/root/finite_log_independent_review` ran
17:07:28--17:08:38 UTC within six minutes. Complete response:
`/tmp/pi-m4-rational-base-paper-review-20261127.txt`.
**D/I: none. Q1: retained open:** a fixed nonzero divisible integer from
actual word avoidance despite changing forcing/branches. **Q2: retained
open:** a distinction using actual rational raw initialization. The critic
reconstructed both divisibility arguments, the exact cleared recurrence,
variable-branch defect and same-carry residual, preserving all domains.

The source contract and elementary proof were inspected as text; the DM PDF
was not available locally or visually verified. The critic also viewed
Dubickas's printed pp.234,236,237 and read their proof passages. Full source
dependencies, Mahler's full proof and auxiliary Akiyama/2025 conjecture screens
were not audited or adopted as theorem inputs. Both fully read guides,
critic skill and replacement procedure were verified unchanged. Caller checks
were inspected without execution, mutation, network access or delegation.
Production integration remains pending; V/M4 remain open.

## Euclidean matrix consumer — 2026-11-27 UTC

Packet `/tmp/pi-m4-euclidean-history-discovery-20261127/` completed at
17:14:07 UTC within its 17:07:39--17:27:39 bound. Authoritative v2 report
SHA-256 `df49e77c7a319631c5127c8840f47f900bf0d0006776dd15df7abba4a4985785`;
active checksum-file SHA-256
`186cb21d9e531a7744a305d238f180d186f7186b50cfb04669e37d2adc414d39`.
Parent unchanged-copy replay SHA-256
`11373a61c4dc3d0a7849091bb27f122ce708f68a13178e693c94b3d303907665`
records exit 0, byte-identical receipt and six preserved originals: 10,030
synthetic updates and two collision fixtures. The original v1 and exact
v1-to-v2 notation-only delta remain available.

Independent `/root/generating_review` ran 17:15:13--17:16:57 UTC within six
minutes. Complete response:
`/tmp/pi-m4-euclidean-history-paper-review-20261127.txt`.
**D: none in authoritative v2; the pre-delivery notation correction was
verified. I: none. Q1: retained open:** actual-history selection beyond the
listed local data. The critic reconstructed the denominator-one conventions,
integer factorization, bounds, congruences and exact collision. It does not
exclude full input matrices, higher precision or other history constraints.

Both complete guides, critic skill and replacement procedure were applied
unchanged. The critic verified all originals and replay evidence without
executing checks, changing files, using services or delegating. The q=1 cases
were assessed algebraically; the finite input loop starts at q=3. No actual
future phase or source theorem was used. Production integration is pending;
V/M4 remain open.

Full combined integration review by `/root/finite_log_independent_review`
ran 17:19:54--17:21:26 UTC within twelve minutes. Complete response and
frozen scope are in `/tmp/pi-m4-history-source-matrix-review-20261127/`.
Baseline `13192550d5c9e6e47ce4bc412f396cb4473315e6`; exact diff SHA-256
`b0c3908506cb1d533036f04e1d29decab6b723dd1d9c92dfbca075f01f8e89f0`;
manifest SHA-256
`177fbe015664df8a13d2bacc27d437f7f034bf8939f9ac56a6f5456ca3a1077f`.
**D/I: none in the full review.** The author notation correction remains
verified. The parent then made the source's conditional Z-number hypotheses
explicit; focused review at 17:23:07--17:23:10 UTC verified that clarification
within two minutes, with no defect. Its sole delta has SHA-256
`63029a964e9bd2e7c5e53e845ad1493f4a88f457d2cb88ce3b08292b91a5ef61`.
**Q1--Q4: retained open:** actual signed history control, a divisible invariant
under omitted words, rational initialization selectivity, and a matrix-history
constraint on the selected representative. No new visitation premise is adopted.

The critic reconstructed all three integrated arguments and verified the
live/frozen scope and all 88 bound files: five production, fifty evidence,
three context, two guides, 17 protected and 11 unrelated. Both complete guides,
critic skill and replacement procedure were applied unchanged. Documentation
(93), process tests (38), whitespace and preservation checks passed as caller
evidence; unchanged Lean was not rebuilt. No reviewer execution, mutation,
service or delegation occurred. Source and replay limits remain as above.
Only the separately reviewed clarification, outcome records and dated discovery
metadata follow the frozen review; unfinished direct-pi work is excluded.

## Disk-count dissection — 2026-11-27 UTC

The worker packet `/tmp/pi-m4-direct-pi-discovery-20261127/` completed at
17:22:44 UTC within its 17:14:18--17:34:18 bound. Report SHA-256
`11e86f408768b08667aa58e1027c0ba1f34d9c5ac606bc70fbe66db0a07a29db`.
Parent source/replay packet `/tmp/pi-m4-disk-parent-review-20261127/` has
manifest SHA-256
`cf1d8f8562e3ce9809983fb3690870fa8577c7898343f7f6fd632af8d064f750`.
It binds eighteen source, report and execution files. Unchanged-copy replay
passed 256 scaling and five dyadic count cases, with byte-identical output
and all three worker originals preserved. Zero pi evaluations were used;
the finite checks establish no analytic theorem.

Independent `/root/generating_review` ran 17:32:58--17:35:52 UTC within six
minutes. Complete response: `/tmp/pi-m4-disk-paper-review-20261127.txt`,
SHA-256 `3aab69791d837295732c26cecb68368dd9efe8d61e35dfc715f055f620e8f768`.
**D/I: none. Q1: retained open:** control of the uncancelled expression with
absolute accuracy sufficient for a target interval, at the selected radii.
The critic reconstructed the smoothing, Poisson hypotheses, transform
normalization, scale identity, fixed-m asymptotic and limited countermodel.

Both full guides, critic/source skills and replacement procedure applied.
All eighteen manifest-bound files matched. The critic read supplied source
text and visually inspected Elkies pp.9--11, including Theorem 2. DLMF TeX
formulas were inspected; webpage domains were supplied by the parent's
source assessment, not independently retrieved. No whole-source dependency
audit or Lean verification is claimed. Caller checks were inspected without
execution, mutation, rendering, extraction, services or delegation. Production
integration is pending; V/M4 remain open.

Full four-path integration review by `/root/finite_log_independent_review`
ran 17:40:24--17:41:54 UTC within ten minutes. Baseline `5d25c546`;
exact diff SHA-256
`e9731ba95a1b8bd5cc51ea84d3a28d8f7860510cb782b29230e433335565b5f1`;
manifest SHA-256
`ea07e6e23cdf62cfa51132e44b1a20768204b4504eed16b52e7dd486e39e6cf4`.
Complete capture and frozen scope: `/tmp/pi-m4-disk-integration-review-20261127/`.
**D/I: none in either review. Q1: retained open.** The critic independently
reconstructed the argument and found no consequential duplication. All 58
bound files and the live diff matched; both complete guides and source/critic
skills applied. Source and caller-execution limits remain as above. No
checker execution, mutation, service or delegation occurred. Documentation
(93), process tests (38), whitespace and preservation checks passed; unchanged
Lean was not rebuilt. Only factual outcome records follow the frozen review.

## Concordance source and positive-index regularity — 2026-11-27 UTC

Worker `/root/m4_initialized_arithmetic_reset` completed at 17:47:21 UTC
within its 17:34:30--17:59:30 bound. Frozen report
`/tmp/pi-m4-initialized-arithmetic-reset-20261127/report.md`, SHA-256
`07d7b80acf797f6d8ad9e7fb6743b242e68287d307f8453149f8981d8ff4acd9`;
inventory SHA-256
`726ffea303c30171f971d336beeb4762c0bc44dcd105948427f00c87ec028661`.
Parent packet `/tmp/pi-m4-concordance-parent-review-20261127/` has manifest
SHA-256 `1ca43e4692ae773d8d9d09ef9966228e1653e5186e1764b2613542410d2ccef7`,
binding nineteen files. Unchanged-copy replay passed with identical stdout,
empty stderr and all seven worker originals preserved. Its finite synthetic
checks and rational threshold comparison do not certify universal claims.

Independent `/root/generating_review` ran 17:50:05--17:53:54 UTC within six
minutes. Complete capture: `/tmp/pi-m4-concordance-paper-review-20261127.txt`.
**D: none. I1/I2: implemented and verified:** separate the checker's threshold
comparison from the pi bound, and restrict odd denominators to integer
arguments. The independently inspected addendum `clarification-v2.md` has
SHA-256 `e29177dd1e93649bc8037cb454117d79689d796c015415e1c0225e837b97f038`;
originals remain unchanged. Production retains both corrections and explicitly
identifies the coefficient g as the isometry, not the initialized forward graph.
**Q1: retained open:** a new arithmetic implication from actual word avoidance.

The critic reconstructed the source contract, floor-concordance contradiction,
positive carry-tail continuity obstruction and synthetic comparison. Both full
guides, critic/source skills and replacement procedure applied. All nineteen
bound files matched. Pila's printed pp.2--4 were read and visually inspected;
the full source proof/dependencies were not audited. The pinned Mathlib pi
bound was inspected, with no new Lean execution. Caller evidence was inspected
without checker/probe/build execution, rendering, extraction, service, mutation
or delegation. Production integration is pending; V/M4 remain open.

Full four-path integration review by `/root/finite_log_independent_review`
ran 18:00:11--18:02:02 UTC within ten minutes. Baseline `ac9688f7`; exact
diff SHA-256 `0ef4fea97b92572d2deba6592f4a17ba99e9fd3ecc7067b5b3749568e4c61927`;
manifest SHA-256
`af316a5e0a0b22f18ee795f6727e17442558763aba197351718c771c0363a98e`.
All sixty bound files and the live scoped diff matched. **D: none. Source
I1/I2: verified implemented. Q1: retained open.** The critic reconstructed
the corrected arguments, found no consequential duplication, and preserved
all source/checker limits. Complete captures and frozen scope are in
`/tmp/pi-m4-concordance-integration-review-20261127/`.

The parent then corrected the stale opening navigation in the handoff,
without removing historical sections. Focused review ran
18:03:45--18:07:14 UTC within four minutes. **Focused I1/I2: implemented
and verified:** replace an overstatement about determining the canonical
cell with the absence of a visitation estimate, and preserve the former H1
anchor explicitly. These are separate from the source I1/I2 above. No
remaining defect or new mathematical question was reported. The final entry
delta `handoff-entry-fix-v3.diff` has SHA-256
`fe8626140d8483bd9f74cba434b63872bb81435b9fdf55dd88e544880e744e81`;
earlier versions are preserved. The rest of the handoff was unchanged at
focused review. Both full guides and replacement/critic context applied; no
reviewer execution, mutation, service or delegation occurred. Documentation
(93), process tests (38), whitespace and preservation checks passed; unchanged
Lean was not rebuilt. Only factual outcome records follow these reviews.

## Inverse selectors and nearby rational seeds — 2026-11-27 UTC

Contracted-rotation worker report:
`/tmp/pi-m4-contracted-rotation-connection-20261127/report.md`, SHA-256
`faaffdf470df01c9b18620748b85cbca1768bd56ed2b74cce89f70f4a0ecdcdd`.
Parent manifest SHA-256
`7850835f566aff95c32015599ed88d733a9aa6c74edd1ca37686041ad88d22a0`
binds 38 files. Unchanged replay passed with identical output and sixteen
originals preserved. Independent `/root/contracted_selector_review` ran
18:15:40--18:18:42 UTC within six minutes. Full capture:
`/tmp/pi-m4-contracted-paper-review-20261127.txt`, SHA-256
`784505d3ce73674ee0f9643312b6fc457f6a0e02f69dd01bd718560870261ff7`.
**D: none. I1: implemented:** the synthetic-history obstruction requires
continuity outside finitely many breakpoints. Focused review at
18:20:22--18:20:28 verified the immutable clarification; full capture
`/tmp/pi-m4-contracted-paper-review-focused-20261127.txt`, SHA-256
`5fbc34bd52ab5c622eab2536c9c4c9c6ccfc28982bac6c9a4a7192841bc7ef4f`.
**Q1/Q2: retained open:** actual-history-preserving selection, and a precise
backward-chain consumer for an algebraic alternative. The source's external
transcendence proof was not audited; the discontinuity qualification was
inspected in source text and rendered pages. No stronger draft claim is used.

Global-history worker report:
`/tmp/pi-m4-global-inverse-history-20261127/report.md`, SHA-256
`cd82c583b444e9dcb443465708f4ac9724acf50b981920f52efa2a187be091d0`.
Parent packet `/tmp/pi-m4-global-inverse-parent-review-20261127/` has manifest
SHA-256 `9e822a73b39f7ab47eb4d9ce3738bae6c992efaf91b5280bdac12c0af3416e3e`,
binding 41 files. Unchanged replay matched 4,848 exact assertions, empty
stderr and all 31 originals. The failed overly tight real bound is retained;
the corrected bound is `16^(1-j)`. Parent reconstruction clarifies that each
fixed rational competitor retains asymptotic denominator growth; exact
profiles and uniform-in-family controls are not retained. Independent paper
review by `/root/contracted_selector_review` ran 18:28:15--18:31:18 UTC
within six minutes. Complete capture:
`/tmp/pi-m4-global-inverse-paper-review-20261127.txt`. **D: none. I1/I2:
implemented:** the original 240-root count constrains times 1 and 2 (the
production summary omits that count); unwrapped state differences are exact,
while normalized differences include an integer. The immutable parent
`clarification.md` records both without editing the original evidence.
**Q1: retained open:** actual-history arithmetic regularity. The simultaneous
survivor-count question remains unproved and is not adopted as promising.

Both full adversarial guides and the replacement procedure apply. Source
and critic skills were applied to the assessed material. Finite checker
fixtures do not certify the universal arguments; no Lean theorem or M4
acceptance is claimed. The separately active AGM discovery is outside the
adopted scope.

Full four-path integration review by `/root/finite_log_independent_review`
ran 18:34:41--18:38:28 UTC within ten minutes. Baseline `ff5a5dbc`;
initial diff SHA-256
`a2dac1aac0075d1bb5503af5e024d0cdd5bb658095ee9a8e852ede5a3595a857`;
manifest SHA-256
`0382ada59add123dcdbe43a78f827ec8420c24fd5791196797fbb1d7abdc763a`.
All 132 bound files and the live diff matched. **D: none. Prior I items:
verified implemented. Integration I1: implemented and verified** in focused
review at 18:39:34--18:39:44 UTC: explicitly use circle sums and differences.
Its complete delta SHA-256 is
`aaf650671346bca7c1a0f6133045238ae14be2a50fc363dd2bc6cfa61a29142c`.
**Q1/Q2: retained open.** Complete captures, frozen scope and focused delta
are in `/tmp/pi-m4-inverse-integration-review-20261127/`. Both full guides,
critic/source skills and replacement procedure applied. Source/receipt limits
remain as above; no reviewer execution, mutation, service or delegation.
Documentation (93), process tests (38), whitespace and preservation checks
passed; unchanged Lean was not rebuilt. Only factual outcome records follow
the focused repair.

## AGM approximations and selected-root signs — 2026-11-27 UTC

The mathematical owner is the
[AGM assessment](../m4-approximation-interfaces.md#agm-units-smaller-fields-and-the-missing-interval-estimate).
All four investigations are paper mathematics with finite exact checks.
No new Lean result, V theorem, carry-parity theorem or M4 acceptance is claimed.
Brent's retained primary PDF has SHA-256
`d743c13afc9868f7795f1e8539943399d9aec70d2e656b07e24202a3bb512737`.
Printed pages 6, 8, 9 and 10 were inspected across the source reviews; the
complete theta/elliptic-integral dependency proof was not audited or formalized.

The first AGM packet is specifically `agm-report-v1.md` in
`/tmp/pi-m4-fresh-mechanism-reset-20261127/`, SHA-256
`cfa9582f6ac27912018d9ed3d0787b22873ae2ea0537e288287427d7bed4b8b6`.
The old unprefixed report there is a different Gaussian investigation.
Two accidentally overwritten historical scratch files were exactly restored;
all seven original manifest entries and later all 28 historical scratch
evidence hashes matched. No repository file was affected. The new packet
excludes old evidence; subsequent scratch directories were verified new.
Parent packet: `/tmp/pi-m4-agm-parent-review-20261127-183733/`, manifest
`68645ae81b9ec5c1d0bbb3ea22cb95835f5e8cfdd1f1c73a9ed5a071576347bc`.
Unchanged replay passed 773 exact checks, preserving eleven originals.
Independent `/root/agm_unit_review` ran 18:45:54--18:49:48 UTC within ten
minutes. **D1: corrected and verified:** the initial D/U comparison is
non-strict at m=1; its strict bound by 1/32 remains. **I1: implemented:**
the residual domains are natural m,n, integer p, |p|<=4Q and 4n>=m+1;
the odd-norm subcase additionally requires 4n>m+1 and odd p. The immutable
`residual-domain-clarification.md` and production owner retain these.
**Q1: unresolved:** actual window visits. **Q2: retained evidence limit:**
complete source dependencies. Full review is `paper-review.txt` in the parent
packet; the earlier correction is in its immutable assessment.

The compensated-F packet is
`/tmp/pi-m4-agm-compensated-trace-20261127-1845/report-v1.md`, SHA-256
`ce89ee91c8cbea7005ad0c6a1ea9796d5a75ae682b63916b8c6caeb524c933d5`.
Parent packet: `/tmp/pi-m4-agm-compensation-parent-20261127-185904/`, v2
manifest `cb102612b623c048419543329ddf3a59c891dc58f1615ef4a8bcba9fb08aa969`.
The readable assessment-v2 preserves the first assessment; no frozen evidence
was rewritten. Unchanged replay passed 132 checks, preserving eleven originals.
Independent `/root/agm_unit_review` ran 19:05:10--19:08:10 UTC within eight
minutes. **D/I: none. Q1: unresolved:** interval placement. **Q2: retained
source-audit limitation.** The reviewer distinguished the compensation
polynomial from the exact norm polynomial, the m>=3 signed result from its
m=1 fixture, absolute height from coefficient height, and precision gains
from visits. Full return: parent `paper-review.txt`.

The exact-norm Newton packet is
`/tmp/pi-m4-agm-exact-norm-newton-20261127-1858/report-v1.md`, SHA-256
`4db4bf0106688ed0e01d10d00128710cb1f88a3e0094768e77f5a43507e62ace`.
Parent packet: `/tmp/pi-m4-agm-newton-parent-20261127-1912/`, manifest
`aac709c903f2fe9c1c5490ef168f2e07615540471dfba1a030ca92828dc8ae2c`.
Unchanged replay passed 200 checks, preserving seven originals. Independent
`/root/agm_unit_review` ran 19:10:16--19:13:24 UTC within the assigned
19:10:00--19:20:00 bound, reassessing at 19:12:03. **D/I: none. Q1:
unresolved:** interval placement. **Q2: retained:** J!=0 must be proved or
the zero case handled at any norm application; universal irrationality is
not claimed. **Q3: retained source-audit limitation.** Cancellation, signs,
full-window constants, height and degree were independently reconstructed.
Full return: parent `paper-review.txt`. The positive sign relative to pi is
eventual; the all-m inequality is only Y_m>gamma_m.

The phase-consumer packet is
`/tmp/pi-m4-agm-phase-consumer-20261127-1855/report-v1.md`, SHA-256
`43a8938f10a9cf95fadb2fdeb775cab86f979cf8f320517b2fb6d48131899979`;
manifest `e9fd97aa224047a817891b20510637d957b2e4f2b8ee78b90ad9c2c6c37eeff1`.
Parent packet: `/tmp/pi-m4-agm-phase-parent-20261127-1915/`, manifest
`95954010e8a19f0c918053e8b0cf6558852baf2640b75174ea7d4e0097c391f1`.
Unchanged replay passed 143 checks, preserving seven originals. Independent
`/root/finite_log_independent_review` ran 19:13:12--19:16:22 UTC within ten
minutes, reassessing at 19:15:50. **D/I: none newly found.** Worker D1/D2
are rejected candidate inferences, not defects in the final argument; those
rejections are retained. Worker I1/I2 are implemented: distinguish field
signature from real polynomial roots, and finite-window seeds from a fixed
infinite avoiding seed, including all lost hypotheses. **Q1: unresolved:**
the sign-count lower bound for exact S_0=1. **Q2: retained source-audit
limitation.** Full return: parent `paper-review.txt`.

Both full adversarial guides, the replacement procedure and critic/source
skills applied to the respective scopes. Reviewers reconstructed arguments,
inspected files/hashes and retained source images, and distinguished caller
execution receipts from independent review. No reviewer executed a checker,
probe, build, rendering or extraction, wrote files, changed Git, contacted a
service, installed tools or delegated. Finite arithmetic does not prove the
universal arguments, and reviewer agreement is not a kernel certificate.
The open visit/sign-count questions block V/M4 acceptance.

Full four-path integration review by `/root/finite_log_independent_review`
ran 19:21:52--19:26:20 UTC within twelve minutes, with reassessment at
19:25:54. Baseline `116f072d`; exact diff SHA-256
`ef3b3df69edaefe21248ace2fa620f0f4c1db0e5fad0f90ad3fd0ffcc117b382`;
manifest `95225e719c0665ad4c4b08557c2b7d4e5957eb2b6c4e00ea7afba09f7cdb9ae7`
bound 81 files. The live diff and all bound files matched. **No new D/I
items. Prior D1 and I1: verified corrected/implemented in production.**
The finite-window distinctions were likewise verified; no consequential
duplication was found. **Q1--Q3 remain explicit:** actual sign counts,
nonzero Newton residuals at applications, and full analytic source dependencies.
All 28 preservation hashes and the historical scratch restoration were
independently checked. Complete capture and exact scope are retained in
`/tmp/pi-m4-agm-integration-review-20261127-1922/`. Documentation (93),
process tests (38) and whitespace checks passed; unchanged Lean was not
rebuilt. Only factual review/outcome records follow the reviewed diff.

## Finite word and parity radius extension — 2026-11-27 UTC

Frozen report `/tmp/pi-m4-post-agm-discovery-20261127-1914/report.md` has
SHA-256 `f9bad45e609e8c2921ba798fe21f6e13d28c5d9de4e1ca99425f4a40ae196477`;
manifest `3f7f789a162afd1b548636ffd369825df0b471a90bdd72fe624140dedd2adb29`.
It extends an archived sieve argument in its word and entry-index quantifiers;
it loses that argument's extra odd-prime component and supplies no new
visitation mechanism. The radius observation is elementary general evidence,
not an actual-specific advance. Previously reviewed denominator asymptotics
remain paper inputs; no fresh source proof or Lean certificate is claimed.

Parent packet `/tmp/pi-m4-half-carry-parent-20261127-1933/` has manifest
`5e941058288376045d4878e804b59b77a2276b8c8ff8e4241111307f4e8bbee4`.
Unchanged replay at 19:33:19 UTC passed 2,586 synthetic exact checks, exit
zero, identical stdout, empty stderr and six originals preserved. The parent
reconstructed the cylinder, open-interval sieve, uniform quantifiers, formal
mod-2 identity and root-test argument within its five-minute bound.

Independent `/root/finite_log_independent_review` ran
19:33:13--19:34:58 UTC within six minutes. **D: none. I1: implemented and
reviewed at packet level:** take the interior of the composed closed interval
as J. The production owner now uses that wording. **Q1: unresolved:** a
constraint on the same actual numerator over unbounded nested histories.
**Q2: unresolved:** parity does not supply analytic continuation or rigidity.
Neither question invalidates the finite extension; both leave V and the
odd-carry target open. Full return is parent `paper-review.txt`.

Both complete adversarial guides, replacement procedure and critic context
applied. The reviewer checked five worker artifacts, six parent entries,
replay identity and preservation; assertion counts/exits remain caller
execution evidence. No reviewer writes, checker/probe/build execution,
rendering/extraction, Git mutation, network, installation or delegation.
Production integration review remains pending.

## Prime-power column source test — 2026-11-27 UTC

Frozen report `/tmp/pi-m4-backward-structure-reset-20261127-1929/report.md`
has SHA-256 `b6bb6799938636f329b52125be89e6ea99499e3398c97bbb4713013f5f9b61e1`;
worker manifest `57abbd005c4aad7d42231aba4b9769df0209f799e8611d8e402f3dd6af66e306`.
The source PDF hash is
`9d1510fc72b6298295a3f10ca6d314936d083bc698982e0386e02bd8c9d9108f`.
The worker froze at 19:42:01 UTC within 19:27:48--19:47:48, reassessing
at 19:36:48. It distinguishes a different decomposition from the earlier
frozen-prefix source application, without claiming novelty or a new V proof.

Parent packet `/tmp/pi-m4-columns-parent-20261127-1946/` retains unchanged
replay, source pages and assessment. Replay at 19:45:00 exited zero with
1,208 synthetic exact assertions, identical stdout, empty stderr and all
five originals preserved. Parent reconstruction and visual source inspection
finished at 19:51 within its eight-minute bound. The v2 manifest is
`51d875e2a3350a8a0f054a2c4583cc3d2b196358dac848b8a6ae879fc3064076`.
It preserves the original manifest and normalized review transcription; the
full verbatim return is `paper-review-verbatim.txt`, SHA-256
`30980baa483d30d3972e2d337b54527eb08bc10dab190d5feaecc72afcda83da`.

Independent `/root/finite_log_independent_review` completed at 19:48:53 UTC,
with reassessment 19:48:30, before the communicated conservative 19:54 target.
Its initial clock output was lost during compaction; the first recovered
clock is 19:47:02, and the missing start time is not certified.
**D: none. I: none required. Q1: unresolved:** actual sum correlations.
**Q2: unresolved:** uniform early visits with the BBP tail margin.
**Q3: unresolved:** the exploratory insertion test has no proved real-visit
consumer. These do not invalidate the limited column calculation; they
prevent its use as an unconditional V argument.

The reviewer reconstructed all three paper claims, inspected the checker,
source text and rendered printed pages 530,533,535, and verified worker
hashes and parent replay identity/preservation. Both full adversarial guides,
replacement procedure and critic/source skills applied. Earlier analytic
source dependencies were not fully audited. The reviewer ran no checker,
probe, build, rendering or extraction and made no writes, Git mutations,
network calls, installations or delegations. Finite checks prove neither
normality nor universal visits; reviewer agreement is not kernel checking.
Full changed-file integration review and checks remain pending.

Full five-path integration review by `/root/finite_log_independent_review`
ran 19:54:16--19:56:41 UTC within twelve minutes, with early reassessment
at 19:56:24. Baseline `70666670`; exact diff SHA-256
`a14f97c72e67c214a689ff61039ed052cef7b91a8c76ab08a5108636c537177e`;
manifest `537e1b2b27e3e9aec374d6006adef8353ef2b9925aab032e3ee5562c0326f98a`
bound 52 files. Live scope, nested evidence and all 28 protected/unrelated
hashes matched. **No new D/I. Prior finite-word I1: verified implemented
in production.** All five open questions above remain explicit; none is
silently treated as a supplied hypothesis or a theorem. Full capture is
`/tmp/pi-m4-word-column-integration-20261127-1957/review-full.txt`.
Documentation (93), process tests (38), and working/staged whitespace checks
passed. Lean is unchanged and was not rebuilt. The corrected guide-filename
mistake occurred during packet preparation, before review; it was not a
failed review run. Only factual review-outcome records follow the reviewed
diff. This checkpoint does not accept V/M4 or end ongoing research.

## Column unit survival and profile rigidity — 2026-11-27 UTC

The unit/window report is
`/tmp/pi-m4-column-uniform-window-20261127-195029/report.md`, SHA-256
`be7a7cbc3d8f34eea64534bc9d4cd3c4e075f8ae528f8bb736a37d804fbfa93c`;
worker manifest `1371a4b2923ceb4fb567801c2e71a7fd6f8a0c739937bf1041f0420505974c20`.
Parent packet `/tmp/pi-m4-column-unit-parent-20261127-2006/` has manifest
`e983110faa41dd2de2ee769cb6ffb6303920b52d68ee59edfdddac9ad8f313ac`.
Unchanged replay at 20:05:42 UTC passed 87,596 local arithmetic checks,
preserving seven worker artifacts and five inputs. Parent completion was
20:06:44 within nine minutes; its rounded label is clarified separately.
Independent `/root/finite_log_independent_review` ran 20:07:10--20:10:04
within ten minutes, reassessing at 20:09:28. **D/I: none. Q1: unresolved:**
joint unscaled visits with both error margins. **Q2: unresolved:** the selected
inverse branch and correlations between kicks. The complete residue proof,
full-interval discrepancy convention, PNT dependency, varying comparison and
sufficient-only prefix shift were independently reconstructed. Full capture:
parent `review-full.txt`, SHA-256
`2cf0b1fede0c0859c7d78666e3b9a113824b14ee3f59014670c3a292c841560f`.

The fixed-prime source screen is
`/tmp/pi-m4-stoneham-sum-source-screen-20261127-1956/assessment.md`, SHA-256
`2a7dabc5343c0567ec413480e8c4619482227960f1afbed866bc5f88c6bb5551`.
Assessment finished at 20:01 within 19:55:31--20:04:31; later provenance
clarification was part of review. Independent review ran 20:03:03--20:06:17
within nine minutes, reassessing at 20:05:42. **D: none. I1: implemented:**
readable Stoneham copies have one added final LF; Xi also normalizes CRLF.
New exact-source copies match all four upstream Git blob IDs; no frozen
artifact was changed. Clarified manifest v3 is
`8a120a8dcd7dd09297f9208537126a15e7dc1f8853a6d02338807b9ec7edc526`.
**Q1: unresolved:** a consumer for the actual signed sum. **Q2: unresolved:**
uniformity under growing parameters. Full capture is `review-full.txt` in
that packet, SHA-256
`ba6f8e8ef852cc3c50e867a134e43487903e66920cfc5fa7d192d780277da240`.
The exact two-sum, localized-logarithm and Vandehey contracts were inspected;
the external developments were not built, fully audited or imported.

The coherent-profile/common-hole report is
`/tmp/pi-m4-initialized-history-discovery-20261127T195106Z/report.md`, SHA-256
`22e996cf1bc39dd6bd1a2a625a90f787b31db92fd2df5364b3416888812a94cc`;
worker manifest `f5c50cc4eb97d705260c3baba75c1ad27607288e33714db62a60b57d694d97f0`.
Parent packet `/tmp/pi-m4-history-source-parent-20261127-2009/` has manifest
`6efb02731eaef9a27020f0de4364451973c9d356c8ff5c8a4674b17da77a0491`.
Unchanged replay at 20:09:49 passed 41,747 checks, preserving nine originals.
Parent completed at 20:11:15 within ten minutes. Independent review ran
20:11:34--20:15:02 within ten minutes, reassessing at 20:14:39.
**D/I: none. Q1: unresolved:** the selected history's real placement.
**Q2: unresolved:** production of an infinite bounded fixed-support common-hole
family from actual avoidance. The raw/seed/canonical distinctions and fixed
quantifiers were independently checked. Full capture is parent `review-full.txt`.
Source pages 1–2 were visually inspected; the imported Schleischitz proof
and full dependency chain were not independently audited.

All three reviews used both complete adversarial guides, the replacement
procedure and applicable critic/source skills. Reviewers read files/images,
reconstructed arguments and verified hashes/receipt identity. No reviewer
executed checkers, probes, builds, rendering or extraction, wrote files,
contacted services, changed Git, installed tools or delegated. Finite counts
remain caller execution evidence, not universal proofs. No other-prime
exploratory pattern, new Lean theorem or V/M4 acceptance is adopted.
Full changed-file integration review and checks remain pending.

Full integration review by `/root/finite_log_independent_review` ran
20:20:35--20:26:34 UTC within twelve minutes, reassessing at 20:25:29.
Baseline `b98f4a45`; exact five-path diff SHA-256
`0afce9eb078b4b69a8a1f2d8b895964996daeb0a4d3f875ed8986c9dc7e5ffbd`;
manifest `1f84f047410449b464c1d569c4f8043f23259da71f8edfb2183186f8e8b2269f`
bound 82 files. All bound files, the live diff and 28 preservation hashes
matched. **D1: repaired, pending focused verification:** summary statements
omitted boundedness of the fixed-support common-hole seed family. Integer
translates of an avoiding seed form an unbounded counterexample. The log,
handoff and current Q2 summary now retain an infinite bounded family (or
fixed r D_p); the mathematical owner already fixed r D_p and boundedness.
The earlier paper review's abbreviated Q2 had the same omission, while its
reconstruction retained boundedness. Its original capture is preserved;
this paragraph supplies the clarification rather than rewriting that review.
**Prior I1: verified implemented. I2: implemented, pending verification:**
the production interval is now explicitly nonempty. **Q1--Q3 remain open:**
joint unscaled visits/branch control, the selected history and bounded seed
family, and actual signed-sum/uniform-parameter consumers. Full initial review
and exact repair evidence are in
`/tmp/pi-m4-unit-profile-integration-20261127-2020/`. Documentation (93),
process tests (38), and whitespace checks passed before the repair; affected
checks and focused review follow. No Lean changed. This review does not
accept V/M4 or interrupt the ongoing research.

Focused follow-up ran 20:28:45--20:29:31 UTC within six minutes, reassessing
at 20:29:21. **D1 and I2: verified resolved. Prior I1: remains resolved.**
No new defect or improvement. The repair diff SHA-256 is
`9f3236fe7edab7e837b20759755dfbd7fe6294a98e22f53ff43210a140ef2a2e`;
revised full diff `aed7f23eaf80e491192641d709cfa91b07f87bd2a29314934c9e3393dfa593f2`;
fix manifest `3cfa6617a5ae5820554a76b4ba03b1cf4e4e5ef64dffdcf99dbbf48fce03f967`
bound 91 entries. Live scope, original snapshots, 77 original non-production
entries and all 28 preservation hashes matched. Original review history is
preserved in `review-initial.txt`; complete follow-up is `review-followup.txt`.
Affected documentation and whitespace checks passed. The complete cycle found
and fixed one summary quantifier defect, implemented one domain clarification,
and verified the prior source-serialization improvement. Q1--Q3 remain open
and block V/M4, not this limited documentation checkpoint. Only factual outcome
records follow the reviewed repair; no new mathematical claim is added.

## Period division and point counting — 2026-11-27 UTC

Separate Codex reviewer `/root/finite_log_independent_review` examined the
immutable paper packet at
`/tmp/pi-m4-post-profile-reset-20261127T201220Z/`: report SHA-256
`b1fd31c7311eda76fe66af32444651d7558843bb972969195046d21f3b23b90a`,
manifest `b770f7d44c3f22e34a2314a73a437da5d23bb31906999dec40c84b5b31272dc6`.
Parent packet `/tmp/pi-m4-point-count-parent-20261127-2037/` contains assessment
`02789cba96a6564663f7c9711e55ba80508624c7ad4ef15128ed90a4453544e5`,
13-entry manifest `f653f465d80f09be2fcf5410031ab8873b9199406fccc796f292be0f14331675`
and complete return `review-full.txt`, SHA-256
`727511a576174e18020b1fae66fd203c5ef3672966f6ad84d73772a00d111b23`.
The exact scope is the division-family discriminator, actual sample heights,
Pila--Wilkie source contract, complete exponential fixture and floor/lift
obstructions. No production integration or Lean theorem was reviewed here.

Review ran 20:38:15--20:42:49 UTC within ten minutes, reassessing at 20:41:58.
Both adversarial guides were read in full, with unchanged SHA-256 identities
`798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c`
and `c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b`.
The replacement procedure, critic and source-contract skills applied. Review
was read-only: no checker, build, extraction, rendering, network or mutation.

**D: none. I: none requiring action.** The repaired fixture exception
H(1/4,2)=4 and initial failed check remain recorded. **Q1: retained open:**
actual avoidance supplies no additional witnesses contradicting an applicable
counting bound. **Q2: retained open:** the raw BBP graph's definability and
transcendental-part conditions remain unproved; granting them does not repair
Q1. **Q3: retained open:** no pi-specific common-hole division subfamily is
constructed, and the Cantor theorem's irrational-slope extension is not adopted.
All three block a visitation conclusion, not these scoped negative assessments.

The reviewer reconstructed the universal paper arguments and independently
inspected original Pila--Wilkie pages 2--5, including the R_exp example.
Source PDF SHA-256 is
`f00e482c9abce4bb9c2af51a79f5595d360fcd308fb9a261c13fcde5690c70ce`.
All eight worker artifacts plus manifest, 13 input hashes and 13 parent entries
matched. Parent unchanged replay exited zero, byte-identical to the original
257,126-check receipt with empty stderr. Checks exercise finite synthetic
arithmetic, not universal density, height asymptotics or o-minimality. The
complete source proof/dependencies, o-minimality proof and PNT source were not
independently audited. No actual phase/carry census was performed. V/M4 and
odd-carry infinitude remain open; production integration review follows.

## Fixed finite column normality — 2026-11-27 UTC

Reviewer `/root/finite_log_independent_review` independently reconstructed
this positive paper claim using both complete adversarial guides and the
unchanged replacement procedure. Exact worker packet:
`/tmp/pi-m4-fixed-column-normality-20261127T203933Z/`, report SHA-256
`d3be3ecd92e6f3ea4009a5ef366bcefabeb5a5a0660abe956acf9597abab0998`,
manifest `818c4da118e9b6ed4d02a4c25174937b9b69e4578bb31243c8218360708ff33d`.
Parent packet `/tmp/pi-m4-fixed-normality-parent-20261127-2055/` contains
assessment `6bb27fe2193055f0326425278c02f2f415687ab1fec46ca3b49558b298c193fe`,
five-entry manifest `1e73cb4b85fc46a40bc5f1da5720dfb44ba09b2782bd9b97bca6eea2ad8c65c9`,
and complete `review-full.txt`, SHA-256
`30c21ae9ed5a7274b41c92e58972bdb835cd9ec8b900e6d1a4bd431680b95295`.
Review ran 20:54:42--21:00:57 UTC within twelve minutes, with reassessment
at 21:00:02. Baseline HEAD remained `3f354d516832eb5970402696a61607cd193bb5c5`.

**D: none. I: none requiring correction.** Parent's elementary
s_M>=ceil(M/136) refinement was verified. **Q1: retained open:** every target
and starting threshold still needs a suitable growing M with an actual
unscaled visit before the sufficient approximation endpoint, absorbing both
errors. **Q2: retained open:** the qualitative fixed-number rational-affine
step supplies no uniform finite-window inverse-branch estimate. Neither
question blocks the limited fixed-M paper result; both block transfer to V.

Verified scope includes global unit survival, exact level/kick counting,
source domain and explicit constants, weighted level summation, real and
summable tails, circular endpoint treatment and qualitative unscaled transfer.
The reviewer independently inspected Bailey--Crandall printed pages
529,530,533,534. All 17 worker files plus manifest, five parent entries and
ten source-provenance originals matched. Parent unchanged replay exited zero,
empty stderr, byte-identical 103,494-check output. The checks are finite
structural fixtures, not an infinite proof or actual phase census.

Guide hashes remain the two full identities recorded immediately above.
Critic/source-contract skills applied. The reviewer ran no checker, probe,
build, extraction, rendering, service call or mutation. The classical source
proof chains were not fully audited. No kernel proof, production integration
or V/M4 acceptance is certified. Every fixed M>=6 actual T_M is normal at
paper level; growing-M visits and actual odd-carry infinitude remain open.

## Symbolic pumping and seed domains — 2026-11-27 UTC

Separate reviewer `/root/post_profile_mechanism_reset` assessed another
worker's packet under the read-only replacement procedure and both complete
adversarial guides, with the unchanged full hashes recorded above. Scope:
`/tmp/pi-m4-new-history-witness-20261127T203542Z/`, report SHA-256
`2a3423a5c1fc58e85e63cbbe288b8119b8b016a477d41a2dc2fd05b2ee44265a`,
original manifest `a752712d0a89bc3560aad4b42954cd6bea1a750ff6243e3c4e8a4f949d846593`,
separate clarification `7a2f11c34a7967eb742f9c017e5f5b1c70457e61a2078b40dd08b06b8484775e`.
Original frozen files were preserved. Parent packet
`/tmp/pi-m4-pumping-parent-20261127-2053/` contains assessment
`a36844d8d4850efbbc1079a765fbac30d8b885ca9574e2ca0fe4c842a2c20088`,
five-entry manifest `27db12880b07f229f8931e6b6d5727dc21cdd6de804b02ea2f0ea37c34919ae0`,
and complete `review-full.txt`, SHA-256
`c8e3eae4fe9813706b79557042f38da1a98e4e2ff81a63bb4fa40eb66fa071d0`.

Review ran 20:57:43--21:02:44 UTC within ten minutes, reassessing at 21:01:50.
**D: none remaining. Earlier same-session D1: verified resolved** by k>=1
for canonical periodic phases, excluding the all-15 endpoint.
**Earlier D2: verified resolved:** rational phases require irrational BBP
seeds before considering prime support. **Parent domain repair: verified:**
the fractional-prefix splice formula needs q+I(1-a) for the full period.
Equal-length dyadic and unequal-length irrational differences are unchanged.

**Independent I1: implemented in production, integration recheck pending.**
Nonzero dyadic seeds tending to zero have unbounded reduced powers-of-two
denominators. Every single fixed rational slope r with odd p allows only a
bounded power of two in rD_p denominators. Thus no fixed r accommodates the
infinite family; an individual dyadic seed can belong to a suitable rD_p.
This clarifies the family conclusion without a new execution test. The
separate earlier same-session I1, deferring peripheral formalization, remains
accepted. **Q1: retained open:** no infinite admissible-edit mechanism creates
the needed fixed-odd-support family coupled to actual initialization.
**Q2: unchanged:** V/M4 and odd-carry infinitude remain open.

The reviewer reconstructed the symbolic return-loop argument, bounded gcd
cancellation, repunit-specific lifting, finite swaps and uniform raw-hole
threshold. Parent unchanged replay passed 9,268 synthetic checks with identical
stdout and empty stderr; all six original files and the separate addendum
were preserved. The checker does not certify the universal arguments. The
reviewer inspected files, hashes, actual bridge/tail declarations and the
archived consumer; it ran no checks, writes, extraction, network or delegation.
No new audit of the Cantor source's external chain or kernel proof is claimed.
Concurrent production edits were excluded from this paper review.

## Finite normality, witnesses and point-count integration — 2026-11-27 UTC

Reviewer `/root/finite_log_independent_review` read the complete five-path
integration against `3f354d516832eb5970402696a61607cd193bb5c5`:
`m4-fourier-windows.md`, `m4-generating-functions.md`, `m4-handoff.md`,
`research-log.md` and this report. Packet
`/tmp/pi-m4-finite-normality-integration-20261127-2107/` retains
`scope.diff`, SHA-256 `8dfc7ae5fe8a6015d0620c5dfc727f25a59aff358e9144ebfe9b272be61a67d5`,
and 88-entry manifest `a15756a5107f4502c486d624fe6b24b4083fa53709b69db94f3e6fbc07b90f9a`.
Complete return `review-initial.txt` has SHA-256
`961c221731651e3260c9d923ab85beef636745fd7f4ebb666ca17563a56d12a9`.
The review ran 21:07:58--21:15:36 UTC within twelve minutes, reassessing
at 21:12:15. Both complete guides and the replacement/critic/source procedures
applied; no execution checks, service calls or writes were performed.

**D: no new blocking defect.** Earlier pumping D1/D2 and the full-period
clarification remain verified resolved. **Pumping I1: verified implemented.**
The owner distinguishes a family not contained in any one fixed scaled odd
localization from individual seeds. **Integration I2: implemented, focused
recheck pending.** The handoff now makes odd support explicit and uses the
same family-containment wording; support {2} alone is not the required odd
support. The separate earlier advice to defer formalization remains accepted.
All fixed-normality Q1--Q2, point-count Q1--Q3 and pumping Q1--Q2 remain open.
They block V/M4, not the limited paper results. No new proof dependency is
silently discharged.

All 88 entries, five baseline snapshots and 28 preservation hashes matched,
with unchanged HEAD and empty index. Historical source inputs matched the
specified baseline; legitimate owned-file changes were not mistaken for
scratch corruption. Three complete paper-review captures and caller replays
were verified. Documentation (93) and whitespace passed; process (38) passed
earlier with unchanged code. No Lean changed or was rebuilt. Classical
source chains and PNT were not fully audited. The fixed-M normality claim is
paper mathematics, not kernel certification. Fresh joint-early work is
excluded from this integration. The original frozen diff and all records
are preserved while the narrow handoff wording receives focused review.

Focused review completed 21:18:26--21:18:58 UTC within six minutes.
**Integration I2: verified resolved; pumping I1: remains resolved.** No new
defect, improvement or substantive drift was found. Every original Q remains
open. The reviewer verified all 98 current entries, all 88 original entries
through the five before-fix snapshots, the reconstructed repair delta, live
five-path diff, five baselines, 28 preservation hashes, unchanged HEAD and
empty index. Complete return `review-focused.txt` in the integration packet
has SHA-256 `e9c007252766491b11bc4a77f617697e16001027726ccd562f9d4e955019d537`.
The repair diff is `88f865faf67529df14fb0349da4df93fd4c69fcbcef441f35160b0a9f5f38538`,
revised diff `31e6eab6011f040c73ad2c5e8454c1c538168b3d595f457e504f4fe1d37bff72`,
and 98-entry manifest `bb9c383b46ecc306efbb737e05bf450b26ddd9814d795af887a54fcdb6eab5d9`.
The caller's post-fix documentation and whitespace success were inspected;
no checks were executed by the reviewer. This closes the integration review,
not V/M4 or the source/kernel evidence limits. Subsequent provenance searches
and the joint-branch report are outside this frozen mathematical integration.

## Fixed-column provenance and Lean search — 2026-11-27 UTC

Reviewer `/root/post_profile_mechanism_reset` reviewed the parent's complete
source comparison, pinned Lean definitions/statements/proof bodies, selected
search evidence and the literature worker's exact-versus-generic comparisons.
It ran 21:32:47--21:38:50 UTC within eight minutes, reassessing at 21:36:01.
Both complete guides, replacement procedure, argument-critic and source-contract
instructions applied. This was read-only source inspection, not external
kernel replay, exhaustive source-chain review or originality certification.

Parent packet `/tmp/pi-m4-fixed-truncation-provenance-20261127-2123/` retains
report SHA-256 `4fb2447068000eb458e0de71ab71fde5c704ab956784ffd33305ef58f2bb2467`,
query ledger `59c5765311c55c8daf66761a8e48b8b033f61a197a87d4c5d67fb2f8243ee074`,
30-entry manifest `5876f83cb0504ab1269c67f66f5823bc8280d70628457f5793ac0fe7a05fe1a9`,
and complete `review-full.txt`, SHA-256
`29d356897d75d6ab9a16b31affb0dc82fd77e4f266fdd01ebe59ed192ece0190`.
Supplemental `Basic.lean` is `14fa9eeb0430cba5706e962a092d454cad5f8ab4336cc2bb5e9323b9b4be1325`.
The literature packet `/tmp/pi-m4-fixed-truncation-literature-20261127T212426Z/`
has report `70e9c429bfd6ca75b5b62e572fd85ccaa03b99b3f98e07991f26640334ad5ccf`
and 24-entry manifest `b6372b664b90660d91ad4885e37b2b4bdb9e0df8501d6701d92d8ed3541fc6d7`.
It contains the query ledger, exact source identities, rendered theorem pages
and the prior commit-date record. Parent verified every entry unchanged.

**D: none found. I1: implemented, integration recheck pending.** Kano's synopsis
now retains coprime integer bases a,b>1; the separate immutable
`kano-hypotheses-addendum.md` has SHA-256
`b69780ea9045f5969196208fb084d76204cdc6d559d12817531597c33667a419`.
The correction needs no execution test. **Q1: resolved:** the previously
missing `NormalIn`, `shift` and `frequency` definitions were supplied and
verified as the full overlapping-word statement. **Q2: retained limit:**
the reported replay baseline e4809cf differs from inspected 062e66cf; no
external rebuild, full axiom audit, CI or local-pin compatibility claim.
**Q3: retained limit:** no located exact theorem is not proof of absence or
originality; the exact T_M theorem and arithmetic/application are not in Lean.

The reviewer reconstructed the b=16,c=17,L=B=2,d=3 certificate application,
including all denominator floors, zero error after finite integer insertions,
the exceptional-block fraction and final integer dilation. It checked the
same-prime theorem's base/weight mismatch and distinct-prime BBP hypothesis.
All 30 parent entries matched; the supplemental literature report was read,
but its searches and every cited proof were not independently repeated.
The original local proof's separate Codex review is not external human peer
review. V/M4 and the growing-M consumer remain open. The new meta-plan
checkpoint and production integration require their own changed-file review.

## Integer branch and projection tests — 2026-11-27 UTC

Reviewer `/root/finite_log_independent_review` read and reconstructed the full
joint-branch report, checker, parent assessment and centering addendum. Review
ran 21:35:38--21:38:36 UTC within ten minutes, reassessing at completion.
Both complete guides were reread; replacement, critic/source context and
relevant checked interfaces applied. No execution checks, network, writes,
extraction, builds or delegation were performed.

Worker packet `/tmp/pi-m4-joint-branch-cocycle-20261127T210201Z/` retains
report `eeba6e803b7e0c1c9459a13b67390512a517c960474276d620666d0a3a0715ad`
and manifest `20c0e71ffec6e3b8ee5a9a57eb8b1061579d21996d597ff29bd91894e12724e0`.
The separate centering addendum is
`ae31935f8400efffe3067442afed45d95cf760149c87e3510971fa25e97ceb3d`.
Parent packet `/tmp/pi-m4-joint-branch-parent-20261127-2134/` has assessment
`bb22af80b1c920579844dbdd4e8a9b0569aa2c81c4cc28f631642d73d3ac46ed`,
seven-entry manifest `8886e168800e6cf80dd795c188a6f5c4897087891ad53350e2031fb3aefd5c36`,
and complete return `review-full.txt`, SHA-256
`0b97891ab1bb39b8e1221d3673cf9e1146d30beb6797243325373d7b4b9685d4`.

**D1: verified resolved.** The original raw-state closeness statement was
false; subtracting the explicit integer K_n supplies the correct representative.
The addendum also tracks reducing j modulo D. Historical artifacts remain
unchanged. **I1: implemented, production verification pending.** Raw P_n/D
lies in the infinite lattice (1/D)Z; only its fractional part lies in the
D-point grid. Subsequent proofs did not use raw boundedness. **Q1: retained
open:** no argument forces the exact zero branch into every target cell at
the required early scale. Any proposed block identity must retain the
137-pole contribution and give an actual interval inequality.

The reviewer checked the nearest-seed kernel, D/2 branch count, integer
recurrence, unique 137 pole, rounded forcing and separate nonvanishing-tail
argument. All four worker artifacts, three input reports, seven parent
entries and preserved originals matched. The caller's unchanged replay had
exit zero, identical stdout, empty stderr and 53,682 structural checks;
the reviewer read but did not run it. No actual pi phases, T_M values or
initialized BBP prefixes were computed. Fixed-M normality and PNT-dependent
D growth remain supplied paper inputs with their previous limits. No new
source-chain or kernel audit is claimed. V/M4 and odd-carry infinitude remain
open; this paper review alone does not review production integration.


### Provenance, branch and prior-work checkpoint integration — 2026-11-27 UTC

Separate Codex reviewer `post_profile_mechanism_reset` reviewed the exact five-path
integration against `7867c2a80178f95f12ad9f91ef410dec7eae9886` from 21:53:32 to
21:59:45 UTC, reassessing at 21:58:17 before its midpoint and 22:05:32 deadline.
The packet `/tmp/pi-m4-provenance-branch-integration-20261127-2142/` retains
`scope.diff` SHA-256 `3b8efc605f39675a2213a9d017792dab096febd016775c04cee066343c7da64b`,
the 91-entry manifest `87f4720075fdcc6800d95a50d90fecd2bd9564fe086b5bdaa159c66d875034af`,
and full returned review `8a9e99d0f8c07a63c004f15f5be06a4454dfa8b29e97268b58faf5c260088434`.
Both full adversarial guides and the source-contract/critic skills were read.
The reviewer reconstructed the certificate specialization and branch arguments;
all frozen identities matched, including the historical owner's baseline snapshot.

No new D or I was found. Earlier branch D1 (explicit integer centering), branch
I1 (lattice versus fractional grid), provenance I1 (Kano base hypotheses) and
provenance Q1 (actual normality definitions) were verified resolved. Integration
Q1 retains the actual early visit gap; Q2 retains absent external rebuild, axiom
audit, compatibility and exact specialization; Q3 retains undetermined priority.
All are accepted limitations, not waived M4 obligations. Q4 identified missing
command text in the original validation JSON. Fresh command-bound whitespace
receipts at 21:59:16 show both working and staged checks exit zero; the original
93-document and 38-test outputs remain caller evidence. Their checks were not
rerun by the reviewer. The user-approved prior-work checkpoint preserves bounded
reassessment, small-refinement source reuse and explicit originality limits.

The reviewer disclosed one read-only Git status/HEAD inspection despite the
request's stricter no-Git wording; no state changed and no further Git calls
followed. No checker, build, network request or delegation was run. New signed-tail
research was excluded. The parent accepts the review with that disclosed
procedural deviation; no substantive repair is required. Subsequent edits here
record only this outcome. This is an intermediate documentation checkpoint,
not a Lean proof, external human review, V or M4 acceptance.


### Signed tail and full-prefix comparison — 2026-11-27 UTC

The first worker packet is `/tmp/pi-m4-signed-tail-modular-window-20261127T213937Z/`:
report SHA-256 `acf2f29479d3f485e02e750aa2a00e20b8bfa3776caf827facaabd7561b6540b`,
manifest `4659304538c9d937aa9e65a1e6939d4670384c5270ab7e129e3449ad723702cb`.
Parent assessment and unchanged148027-check replay are in
`/tmp/pi-m4-signed-tail-parent-20261127-2156/`; its assessment is
`328e34dbdf8e94255e2a6acc068c4aef1aefb383e7dc67c7812537c57b909923`,
and full returned review is
`8a1629052f4602bb2d30563a55666e55f59e7afb5e42347799ea50ae1aa6286f`.
Separate reviewer `finite_log_independent_review` ran21:55:31–21:57:48,
reassessing before its midpoint and22:05:31 deadline. No D/I was found.
The reviewer reconstructed the infinite mask/remainder, nonzero17 constants,
integer-centered rounding window and margined transfer; finite tests do not
prove those infinite claims. Q1 retains the absent visit; Q2 requested the
strongest simpler-prefix comparison. Both were accepted for investigation.

The resulting comparison packet is
`/tmp/pi-m4-window-prefix-comparison-20261127T215441Z/`, report
`9b3a69c8f650e27c2bc9141fcddfdee559a876b4fb4909a856fdc0da133d2c4a`, manifest
`f09766b919d5d16e04a4348851a1e4d59dad8be75f2900d5c2b953b6380c6e21`.
Parent complete proof/checker inspection and5983-check unchanged replay are in
`/tmp/pi-m4-prefix-comparison-parent-20261127-2204/`, assessment
`ac7f2279baf2d5d33a65c597740a4c271b4e0a14cbeefe368c51397a4fd8ce0c`, full review
`94ac4d0b5abe0ebb940e6decae8b2b9307fb228a64db0e0febea93620582543f`.
The same separate reviewer ran22:05:15–22:07:38, reassessing before its midpoint
and22:13:15 deadline. No D/I was found. Prior Q2 is resolved within the tested
scope: the selected cutoff window supplies no new transfer or finite-frequency
estimate beyond the actual full prefix; the existing first correction is stronger.
Q1 remains actual phase placement, not a failed compiler or missing library lemma.
The tested fixed-order recurrence exclusion retains the prior PNT input and does
not exclude nonlinear, floor-dependent or growing-order representations.

Both full adversarial guides and the critic/replacement procedure were applied.
Worker, input and parent hashes were verified: respectively6/5/17 and6/5/21;
the second review uses the frozen baseline Fourier-owner snapshot after legitimate
production edits. Both replays were byte-identical with empty stderr and caller
exit0. No actual pi period, cutoff value, raw prefix, digit or carry census was
computed. Reviewers read the checkers without running them; no writes, builds,
network, Git operations or delegation occurred. The q-holonomic primary record
was bibliographic context only. No full source audit, Lean proof, originality
claim, positive visit estimate or M4 acceptance follows. Production integration
has its own exact-diff review; these are the completed scratch-paper reviews.


### Tail-comparison integration and publication cadence — 2026-11-27 UTC

`post_profile_mechanism_reset` completed the exact four-path mathematical
integration review from22:12:02 to22:16:07, before its midpoint and22:24:02
deadline. Packet `/tmp/pi-m4-tail-comparison-integration-20261127-2206/` retains
diff `f3154be1b03fc2b4fabd867b6371de55f015f4e86caf301d2dd646e936689669`,
45-entry manifest `f06889d6bbce44a54f6e956e7775a61db5e0e8978643b3609ca4270c952bdcd1`,
and full review `4bddd2f2029116a8f033940a09b19659d5830140b0e21beb49dac51d3c39c33c`.
No D was found. I1 proposes deriving period34 directly from the defining
geometric denominator; the parent accepts its validity and defers optional
cleanup to retain correspondence with the already verified numerical-q proof
packets. Q1 remains actual phase placement; prior Q2 is resolved for this
comparison; Q3 retains source/PNT and representation limits. Q4 identifies the
new user-authorized push cadence, resolved by the separately reviewed policy.
Both full guides were read; all45 manifest and17 protected-file hashes matched.
No writes, checker execution, builds, network, Git or delegation occurred.

The user's regular-push request is implemented in AGENTS, the workflow, current
prompt and handoff. `finite_log_independent_review` reviewed their exact
prospective delta from22:15:39 to22:17:09, before its midpoint and22:23:39 deadline,
using the full strategy/tooling guide. Packet
`/tmp/pi-m4-push-cadence-policy-20261127-2215/` retains diff
`243de775ea1b773489850add37e51963a80db1b46077dad46467424374fca593`, nine-entry
manifest `6d0b5c901ab54f842f8929f6860468d7da2d22346103e6bdfa822cf7e8bca58f`,
and full review `ab67488203028b7851b0d3d44d6c49af9f3f67bb40b8d8425cd52a2c128398fe`.
No D/I was found. Q1, application validation, is resolved: the parent applied
the exact reviewed bytes, preserving the mathematical handoff content, and
observed93-document,38-process-test and whitespace checks exit0. No reviewer
ran checks or changed files. Neither review certifies the other's excluded scope.

The combined seven-path finalization is the verified composition of those two
reviewed deltas, followed only by outcome records. The cadence publishes ready
reviewed work every15 active minutes and at milestone/result/direction events;
no empty commit, force push, PR or background-service promise is introduced.
Mathematical acceptance gates and the open V obligation remain unchanged.

### Actual short-difference paper review — 2026-11-27 UTC

Separate Codex reviewer `post_profile_mechanism_reset` read the complete parent
paper, checker, original critique, dispositions and relevant owner arguments
from 22:26:43 to 22:30:16 UTC, reassessing before the 22:31:43 midpoint and
22:36:43 deadline. Packet `/tmp/pi-m4-short-differences-20261127-2222/` retains
report SHA-256 `ca4ad33d9017877e5c55716b744d819c1ede0c6a34c8f13da64577a8a46ad29f`,
17-entry manifest `dec046997e991b3df0d32f893aeab3e0f0d259d8b4295b217ebcb89696061ad8`,
checker `53d7d908b8565dce49e34d21152d04d5cb10eee8076aa74fc7a66972ea5e0da8`,
and full returned review `78bbe7079628c74b71839c62e0105c3e12eb3d4934023e70173284e3a53f3de5`.
The complete response was requested again after compaction and captured without
re-reviewing. Original frozen artifacts remain unchanged.

No new D was found. Parent D1, the critic's false singleton activation identity,
is verified resolved by summing all primes activating at the index; the
N=7,n=12 two-prime fixture distinguishes the repair. I1, the fixed nonzero
frequency denominator corollary, is implemented in the production proposal.
Critic I1's centered-CRT correction is accepted; critic I2's ordinary-difference
test and the parent's growing-depth extension were independently reconstructed.
Q1 retains the missing signed finite-minorant estimate. Q2 retains the exact
depth/total-shift restriction and permits other methods. Q3 retains the prior
PNT paper input, absent fresh source-proof/Lean audit and limited source screen.
None is waived as an M4 acceptance obligation.

All 17 identities matched at review time, before the production owner edit.
The integration baseline preserves that historical owner. The caller's replay
matched its original receipt byte-for-byte, with exit zero, empty stderr and
83,923 structural checks; the reviewer read but did not execute the checker.
The uniform asymptotic estimates were checked as arguments, not inferred from
finite tests. Both full adversarial guides were applied, with proof-guide hash
`798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c` and
strategy-guide hash `c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b`.
No reviewer writes, checks, builds, network, Git operations or delegation occurred.
The paper review excludes production integration and the operational publication
receipt. It establishes no Lean theorem, originality, character cancellation,
actual odd-carry infinitude, V or M4 acceptance.

### Short-difference integration review — 2026-11-27 UTC

`finite_log_independent_review` completed the exact four-path integration review
from 22:40:24 to 22:43:05 UTC, reassessing before its midpoint and 22:50:24
deadline. Packet `/tmp/pi-m4-short-difference-integration-20261127-2231/` retains
baseline `b5a6f2c1705102942e7c46b68a61ffb05bb9ac16`, diff SHA-256
`21c1b0cef153a4dc7d8fcc627dde290b0351bde0cda051e499a868a5e22ebc28`,
33-entry manifest `598c5715918b4126b52c88a4f77e3d7ec14fd19c8fc669c8f8573c5eb8920dfb`,
and full returned review `e296b48f94d2ff6f99cd7e609693411377781465c93ab7270d003d5a29594689`.
No new D/I was found. Prior D1 and all I dispositions were verified integrated;
Q1--Q3 retain the missing signed estimate, exact operator regime and source/Lean
limits. The parent accepts those limits without treating them as M4 acceptance.

Both complete guides were read. All 33 integration entries, 17 historical paper
entries, five paper inputs and 17 protected plus 11 unrelated-file hashes matched.
Live files matched the proposed snapshots and patch content/ranges/blob identities
matched the saved baselines. The historical CRT-owner mapping was checked.
The reviewer read command-bound caller receipts for 93-document, 38-process-test
and whitespace success, plus the structural replay; no checks were rerun.
Remote verification remains caller evidence. No reviewer writes, builds, network,
Git operations or delegation occurred. Only review-outcome records are appended
after this frozen review. No mathematical acceptance status changes.

### Chang and Wu--Xi contract assessment — 2026-11-27 UTC

The source researcher `fresh_visitation_consumer_critique` completed the bounded
primary-contract inquiry at 22:50:04 UTC. This was source research, not an
independent review. Packet `/tmp/pi-m4-chang-phase-contract-20261127T224045Z/`
retains full PDFs, text, rendered theorem pages, receipts, 16 input snapshots,
report SHA-256 `c48972be94c5f2fd2077b8c5124e32ff91a6a43889d6e1640aba24ff9ad3b609`,
and 50-entry manifest `d3c60cf6488ef9d5afecd548e52edc1283dcf849fa03f1577fda7967d1be894a`.
Its completion records the 22:40:45 start, midpoint reassessment and 22:52:45
deadline. No general search or originality determination is claimed.

The parent verified all artifacts and snapshots and read the complete report.
Chang pages 2/38 and Wu--Xi pages 19/23/32 were inspected visually, with the
remaining cited framework and convention passages read in primary extracted text.
Parent assessment is in `/tmp/pi-m4-smooth-source-integration-20261127-2254/`,
SHA-256 `f76f62375f90b29e67ceb688532505390b9c1e02ea3e250015c8d32b6f271454`.
The natural common-window modulus clarifies the scale comparison without
asserting a character representation. The parent found no source-mapping defect;
the independent exact-scope review remains separate.

The actual split-prime zero constant, growing natural conductors, restricted
interpolation limits and simultaneous activation sum are retained. The first
unsupported bridge is still a source-class representation and useful signed
estimate for the actual coupled phase. Full source proofs, hidden constants,
growing-width control, external Lean builds and axiom audits remain unexamined.
No actual pi, prefix, digit or carry census occurred. The initial Swift cache
failure was repaired with an existing scratch cache; no installation, dependency,
permission or production-code change occurred. This is neither V nor M4 acceptance.

The combined exact four-path source/integration review by
`post_profile_mechanism_reset` ran 22:53:58--22:58:42 UTC, reassessing at 22:57:31
before its midpoint and 23:03:58 deadline. The integration packet retains diff
`67edd710b23fb6a1d102702faf92ba212ee3e5dfc1166c1efda62598c654b9c2`,
74-entry manifest `2c0091e42f28c5e5e92f223aab64d0a466f56c9c264c669325353b24f0b754b2`,
and full returned review `44888195e99d5bcbb7426b3e21bfbfe2dd1a2fef76b768127d61f6c305bd14c1`.
No blocking D was found. I1 is implemented and verified: Wu--Xi's general
framework permits positive squarefree q, including primes; the smoothness
exclusion for a single prime belongs specifically to Theorem 4.3. The natural
lcm also needs a suitable squarefree/coprime separation with its remaining phase
controlled. Repair diff `8421720f0cbca5ca54a3038e7e3d8102c3aba72491d7f8b6fe102434b15a226c`
and repaired-owner hash `b9f510a8f72fe26edbfea60bcff207d02d49d39ec64eda519d516781c6038aa2`
preserve the original frozen artifacts. Q1 retains the actual class/period,
conductor, width and quantitative phase bridges; none is waived.

Both full guides and the complete reports/diff were read. All 74 integration,
50 worker and 28 preservation identities matched; the repaired live owner and
three unchanged proposed files were verified. The reviewer inspected Chang
pages 2/38 and Wu--Xi pages 11/19/20/23/28/32 visually, with remaining cited
passages read in supplied text. No reviewer writes, Git, network, builds,
checkers, rendering or delegation occurred. Caller checks after I1 passed
93-document and whitespace validation (b53858/b9f902); the earlier 38-process-test
result remains an unchanged-code receipt. Subsequent edits record this outcome
only. This is independent model review, not human peer review or a full source
proof/dependency audit. The exact phase estimate and M4 remain open.

### Actual-denominator grid and correction paper review — 2026-11-27 UTC

`finite_log_independent_review` independently reviewed the elementary grid
argument and separate natural-correction comparison from 23:09:14 to 23:16:06,
reassessing at 23:14:38 before its 23:21:14 deadline. The worker packet
`/tmp/pi-m4-selected-phase-discovery-20261127-224812/` retains report SHA-256
`87e7c6f67ef6e037b0ae9c6c6b719c1c703b0a256765e69211ae793be7b759e8` and
12-entry manifest `a003efdfc57d1bd39bc95181fe3418186b33ca963b9cdfe893e581cb7d91913e`.
Parent reconstruction and unchanged-copy replays are in
`/tmp/pi-m4-actual-grid-parent-20261127-2307/`, assessment
`0570f4c6d4f2c3777a0f082ee72408e45864089530558927ce53564cf85b4c1c`,
34-entry manifest `38774903b65f635d12af56b013a7a094d3276fd4a4bb00134046e732b3f48e8a`,
and complete returned review `c619b550c98e5a351504f552a6b9507604731112024db3ae0399b92c5802f541`.
The separate packet `/tmp/pi-m4-grid-correction-comparison-20261127-2310/`
retains report `fa956af6a6d7a6335e96d8f7b2b4bca5c17c41fc5d26f557f01603abdd92901c`
and eight-entry manifest `4f76a92f7f26a956d86c9577d9cc111602d0a79e8ec78dd19487a4c52d236b00`.

No D was found. I1 is implemented for integration verification: normalized
unit numerators, one complete period and fixed word length before choosing the
anchor prevent a normality or reversed-quantifier claim. I2 explicitly retains
Kominers's m>=3, 1<|D|<m and normalized coprime source domain. I3 puts the
moving-set toy on R/Z with every translation and recurrence modulo one. Frozen
reports remain unchanged. Q1 retains the actual early numerator/circular-tail
selection gap. Q2 retains the limited correction family and absolute-shadow
comparison; other cosets, initial hits, circular coincidences and other rational
approximants remain open. No improvement was requested for the comparison itself.

The reviewer reconstructed the actual unique pole, Euler covering, every other
prime-power order bound, LTE/CRT subgroup, unit permutation, grid counting and
fixed-word conclusion. The separate comparison's uniform high-prime divisor,
17-valuation, dyadic preperiod and two incompatible time scales were checked
against the owner arguments. All 12/34/8 identities and manifest digests matched.
The three caller replays exited zero with generated receipts byte-identical to
the originals; reviewer read but did not execute the checkers. The comparison
has no new finite test; its deductions are mathematical arguments from the
stated inputs. Primary Kominers and Lin--Wu--Yang contexts were inspected, but
the main elementary grid proof imports neither external estimate.

Both full adversarial guides and the critic/source-contract skills were applied;
guide hashes remain `798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c`
and `c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b`.
No writes, checker execution, network, Git or delegation occurred. No fresh
Korobov/PNT proof audit, external Lean certification or literature-wide novelty
determination is claimed. PNT dependence remains in the asymptotic chronology
and correction comparison. Production integration and I1--I3 verification have
their separate review. Actual visitation, odd-carry infinitude and M4 stay open.

### Actual-denominator grid integration review — 2026-11-27 UTC

`post_profile_mechanism_reset` completed the exact four-file review from
23:23:50 to 23:27:07 UTC, reassessing at 23:26:41 before the 23:35:50 deadline.
Packet `/tmp/pi-m4-actual-grid-integration-20261127-2313/` retains baseline
`dbba18d2cd3649bfb00392d26ac595b793fdc636`, frozen diff
`70a638787a6e1c249ffa620d7588ec74cee5ea74f2605791f819a9e1f6189843`,
50-entry manifest `062b5f9e72bd17ade6c7ffa27f91dc17a5bd66f2b489a9692c0e77893688d28f`,
and full returned review `ac5ee29f8efd9bcb76c2ff3d8e84eaebd7577bc335492fa703329dc67909f257`.
No D was found. I1--I3 were verified implemented. New I4 is accepted, implemented
and verified: the source-context bound explicitly requires a prime p not dividing
m. Repair diff `7bac0eff978befd7beec38f921e1bc1440eccdd00f8aec3f38f24289eed3a566`
and owner `50992a5ac5893b63461fb11d2ef505af821f1716e923699ecefef400e77c10af`
preserve the original frozen artifacts. Q1 and Q2 retain actual early selection
and the unexcluded alternative transfer mechanisms; neither blocks the stated
paper result, and neither is discharged by it.

Both full guides were read with the preceding hashes. All 50 integration,
12 worker, 34 parent, eight comparison, 17 protected and 11 unrelated identities
matched, using the explicit historical-owner mapping. The reviewer reconstructed
the elementary argument and separate PNT-dependent uniform comparison and
inspected caller receipts without executing checks. The final caller validation
must cover I4 and these outcome-only appends. No reviewer writes, Git, services,
builds, checker execution or delegation occurred. This is independent model
review, not kernel checking, human peer review, a fresh PNT/Korobov audit or a
novelty certification. No mathematical completion status changes.


### Full 17-coordinate discriminator — 2026-11-27 UTC

`finite_log_independent_review` reviewed the archived-sieve specialization from
23:25:27 to 23:27:35, reassessing at23:27:07 before its23:35:27 deadline. Worker
packet `/tmp/pi-m4-full17-coordinate-20261127-231627/` has report
`198841b38702a266c903001680bc867c3a6efd74145e6d877c40408ff6e68df6` and
five-entry manifest `72527eba59c588e9d95dd4b1cdddf1e663e7b2db89825d1fe33098cbca6f0583`.
Parent packet `/tmp/pi-m4-full17-parent-20261127-2327/` retains assessment
`fb50fdb66b357f03f934e7a30f883a9bcfe769b1e38784d483183cb7ef6c0bef`,
seven-entry manifest `9ac366367a0269928f3cae194869a411e801d3a28b9354b78fdf25c4957f2ea0`,
and full review `b0d1a37b105835977e17c64ced75ab4a5678a1f4672b2fe3240bc08c47f2dea1`.
The parent reconstructed the argument and replayed the unchanged synthetic
checker:84 progression and36 CRT fixtures, exit0, byte-identical receipt.

No D affected the eventual conclusions. I1 is accepted and implemented in the
concise production summary: require k>=1 for the unique-pole argument. I2 is
accepted and implemented: the complementary coordinate modulo M changes, while
individual complementary prime components are not controlled. Q1 retains the
missing actual complementary-numerator/history estimate. The archive-equivalence
recommendation is implemented by cross-reference rather than a duplicate proof.

Both full guides were read, with the preceding unchanged hashes. All worker and
parent identities matched; the historical prime-owner input matches the retained
proposed snapshot of the grid integration packet. Reviewer inspected caller
receipts without executing the checker. No reviewer writes, Git, network, builds
or delegation occurred. PNT remains an archived paper input. Production integration
is a separate review; no infinite avoidance, novelty, Lean or V claim follows.

### Elementary grid contract and first Lean boundary — 2026-11-27 UTC

`finite_log_independent_review` reviewed the contract and frozen first support
probe from23:37:02 to23:39:23, reassessing before midpoint and its23:47:02 deadline.
Packet `/tmp/pi-m4-grid-lean-start-20261127-2330/` retains the root-imported v6
probe `e6d24579ddf8e67f3aa860549913c0c53e66dbcd1ad4e7d64af73f222f4da551`,
repaired contract `1d2d2ec4a0d3757161ba20ef39e22f10b85203f6dd1f0d6033b370076d15b124`,
repair diff `feb3e36ed76cfa08cf00f1c27c0657d3bb0463e2c0a0b08a28bf4900f3cac399`,
compiler receipt `b83bf928c599f7ab2a0d6d85bdbff8ea1f4f57a4f564326934bccf862b2345e1`,
and full review `d29df8c7b159bbb1fb9014f3b95e4257e8d2f9ba40afb0ae6ee57683dbe8229c`.

No D was found. I1 is implemented and verified: the final complete-period count
quantifies every normalized unit numerator, positive period, real casts and the
half-open interval. I2 is implemented and verified: all anchor indices are natural
and the exact division identity must be proved. Q2's missing compiler evidence
is resolved by the retained exact exit0/stdout/hash receipt. Q1 retains all
unproved selected-valuation, covering, order/CRT, counting and anchor/word steps.
The first probe proves genuine rational-prefix and denominator lemmas, not a
wrapper around those missing conclusions.

Both full guides were read with the preceding hashes. The reviewer inspected
complete source, existing definitions, exact ten printed axiom lists and all
contract versions. Parent compiler exits included initial cast/lemma-interface
failures, followed by the clean accepted v6 run; failed elaborations were never
accepted. No reviewer writes, services, Git, builds or delegation occurred.
Production exports, guarded audits and exact changed-file review remain separate.


### Rational-prefix production integration — 2026-11-27 UTC

`post_profile_mechanism_reset` reviewed the exact nine-path change from
23:46:33 to 23:50:48 UTC, reassessing at 23:50:26 before its 23:58:33 deadline.
Packet `/tmp/pi-m4-rational-prefix-integration-20261127-2340/` retains baseline
`a5aaf53d59c081bf6da27ff7cce062dd3ab45ccd`, diff
`17ad977bb5638c6f025e68aa8a427acfb97d1b6fb9907b810a4dec196d5bdef8`,
51-entry manifest `91ca359d0f4d71202c7b270adf9633cbc392fed678134f8a4c5f525cd0912bdd`,
and full review `ee516e98bac23b24496c5409f9d12b6fbd46220a54ec3b302dda2d93724b2b01`.
No D was found. I1 is accepted, implemented and verified: supplemental exact
command bindings, hash `b9e5a644c4ed0c2093305cf7cdf66b34c55c8d2882180578474269c3fc7804d5`,
resolve caller-receipt provenance without claiming a rerun or replacing frozen
artifacts. The reviewer found no justified simplification of the product-based
denominator proof. Earlier full17 and contract I/Q dispositions were verified.
Q1 retains every unfinished full-grid production and actual-selection obligation.

All nine live/proposed, 51 manifest, 15 protected and 11 unrelated identities
matched, with both historical mappings. Both complete guides were read with
the unchanged hashes above. The reviewer inspected every public theorem, root
export, exact Test type/definition guards, all twelve measured axiom guards,
and the boundary example that actually instantiates the n=0 recurrence bridge.
Caller full build, Test, 93-document, 38-process-test and working/staged whitespace
checks passed; no pins or old problem definitions changed. No reviewer writes,
Git, network, build, probe, checker execution or delegation occurred.

Only review-outcome/status records change after this frozen review. Final affected
documentation/whitespace and exact staged identities are checked before commit.
Concurrent arithmetic and terminal-valuation proofs remain separate scratch
work; this review does not certify their production integration. The elementary
grid theorem, V and M4 remain incomplete.


## Elementary grid production integration — 2026-11-28 UTC

**Status:** complete elementary statement kernel checked and independently
reviewed; publication follows final affected checks. Baseline `a0597c124329e3a25b5c4c0b628c05da5187100e`. The task-owned
scope is eight new Lean modules (`PrimeDenominator`, `EulerCover`, `PrimeGrid17`,
`ShiftedGrid`, `RationalHexOrbit`, `FiniteWordDiscrepancy`, `RationalGridDiscrepancy`,
`DenominatorGrid`), the root export, Test, proof plan/blueprint, prime-compression
owner, M4 handoff, research log and this record. Unrelated files and the sixteen
protected source/pin identities are preserved. The exact baseline/proposed
files, diff, preservation identities and validation receipts are retained in
`/tmp/pi-m4-grid-production-20261128-0007/`.

The intended claim is the complete elementary contract: actual inclusive BBP
prefix, selected 17-valuation and prime-order bound, positive complete rational
period, every unit numerator, all grid translates within that period, normalized
Ico-count discrepancy strictly below17^(-d), and infinitely many actual prefix
indices containing every word of each fixed length. The actual result assumes
d>0, r>1 and the explicitly defined Euler-cover congruence; the arbitrary
numerator additionally retains coprimality with the full denominator. Neither
actual-prefix result assumes discrepancy, visitation or normality. Words start
inside the period and may cross its boundary. V and M4 remain open.

### Independent component review cycle

All reviews used the current replacement procedure and both full guides: Lean
`798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c`,
strategy/tooling `c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b`.
Reviewers inspected files/receipts read-only; they ran no builds, probes, network
or Git operations. Parent replays are caller evidence, not independent execution.

| Scope | Reviewer and completion | Disposition |
| --- | --- | --- |
| Earlier arithmetic and terminal valuation | `/root/finite_log_independent_review`, 23:46:23 | No D/I; assembly question carried forward. Full capture in the initial grid-start packet. |
| Euler covering | Same reviewer, 23:56:42 | No D/I; actual consumer and arbitrary anchors verified. Full capture in grid-assembly packet. |
| LTE/CRT/real grid, actual decomposition, local grid count | Same reviewer, 00:05:43–00:09:19, within12minutes | No D/I. Q1 full-period/actual composition subsequently supplied by the new consumers; subject to final integration review. |
| Finite averaging and period/index interface | Same reviewer, completed00:14:04 before conservative00:21:19 deadline | No D/I. Q1 closure/count composition supplied; literal coset partition unnecessary. Q2 historical compiled-root limitation documented below. |
| Fixed-word consumer | Same reviewer, 00:18:51–00:19:58, within8minutes | No D/I. Q1 actual discrepancy application is supplied by `bbpCover_prefix_words`; subject to integration review. |
| Five complete-period composition declarations | `/root/fresh_visitation_consumer_critique`, completed00:22:33 within10minutes | No D/I/Q. Reviewer authored counting helpers but reviewed only the other agent's new composition, using separately reviewed dependencies. |

Full returned successor reviews are preserved as `component-review-full.txt`,
`averaging-period-review-full.txt`, `word-review-full.txt` and
`composition-review-full.txt` in the integration packet; their exact identities
are in `component-review-capture-hashes.json`. Frozen worker manifests and
accepted source files are linked by the validation packet. No recommendation
is dropped: every D/I category was empty; the stated open application questions
are closed only by the separately checked consumers, and V remains open.

### Evidence and remaining acceptance

Parent replays of the accepted worker sources all exited zero with only the
permitted three axioms. Intermediate root source hashes were reconstructed
exactly where needed and explicitly labelled reconstructions. Some historical
root `.olean` files were overwritten by ongoing integration and are unavailable;
no claim of retained historical compiled-input verification is made. Fresh
replays and final production checks provide new kernel evidence. Failed
elaboration, transient missing-build-input and malformed test-fragment outputs
are excluded from acceptance. No placeholder or bypass was written.

The final root build and expanded Test passed. Test guards every new public
theorem's exact axiom list and type, the seven new definition bodies, and
actual theorem instantiations at endpoint/empty-word/zero-word/trivial-modulus
boundaries. Documentation/process/working and staged whitespace checks also passed. The
immutable changed-file review remains before final staged inspection, commit
and remote push.
The elementary proof uses no PNT or Korobov assumption. Timing comparisons stay
paper mathematics, and no π visitation or M5 assembly is claimed.


### Final review and dispositions

`/root/finite_log_independent_review` reviewed the immutable16-path diff from
00:27:01 to00:32:00 UTC, before its00:47:01 deadline. It reconstructed the full
statement and verified all72 manifest entries, exact diff application,49 public
type/axiom guards,seven definition checks, all ten actual-consumer theorems and
16+11 preservation identities. No mathematical, interface or trust defect was found.

The sole improvement I1 corrected the owner's obsolete “No Lean proof” sentence
while retaining originality as undetermined. The focused verification ran
00:33:33–00:33:38, before00:38:33, and confirmed the exact repair and unchanged
original packet. No new finding was raised. Q1 prior composition is resolved;
Q2 historical compiled-input limitations remain disclosed; Q3 final affected
documentation/whitespace validation is completed before committing; Q4 actual
early visitation remains open. This completes the elementary formalization
review, not M4.

Initial diff SHA-256:
`57bb4dcaec7cf8cf18b4eea42acd3b491e5c8b99989e7486895c5533e2e3f6d3`;
72-entry manifest:
`4a47148b4d7631e74c8e441a4a00de1ccf164799221221a935108b2309c9b7a8`.
Full review `integration-review-full.txt`:
`a6dc941a426ee0c549385ae7ae6c2022bffcb62be710f4ad163117fa6fb77fc3`.
I1 diff `fix-I1.diff`:
`4e41d53e5b8be5fe38edd3835ad317c62808070b8f051eca67958e78b422ac3d`;
repaired owner:
`01fbe0547478f4e19ffca4c4ebf60c987e30e2904db6aa865276dce8cee77420`.
The full focused return is `fix-I1-review-full.txt` in the same packet. Final
status edits describe these outcomes only; no Lean source changed after review.
Final scope/validation/publication receipts are retained separately without
altering the original manifest.


## Post-grid mechanism discriminators — 2026-11-28 UTC

These paper investigations follow the published elementary grid formalization.
They do not add a Lean declaration, early actual visit, or V/M4 acceptance.
The exact production scope is based on `be618ab`; changed-file review is complete as recorded below; final
validation is recorded before publication. Both complete adversarial
guides and the user-directed Codex replacement procedure apply.

### All-grid timing and finite-log cutoff review

`/root/finite_log_independent_review` independently reviewed packets A and B
from00:47:17 to00:55:41 UTC, before01:02:17. The midpoint update and complete
D/I/Q return were received. It reconstructed the squarefree-support lemma,
same-grid return bound, even-denominator/transient case and uniform natural-K
comparison. It also reconstructed the initialized finite-log root filter,
short-to-full cutoff conversion, complement identity and formal truncation
discriminator, and inspected the retained primary theorem pages.

A has no defect or improvement. A-Q1 retains actual early selection outside the
complete-grid traversal mechanism as open. B has no remaining defect. B-I1
clarified the field: the root sum uses the eight distinct roots in an
algebraically closed characteristic-p field, not all roots in an arbitrary
product algebra. The reviewer verified the exact sole original-to-v2 delta
and preserved originals. B-Q1 retains the selected short actual-phase sum
estimate; neither a full-log identity nor the examined source theorem supplies it.

Packet A: `/tmp/pi-m4-all-grid-timing-20261128T003903Z/`, report hash
`c4fe7581e1c38d69363a6f16d504309f1a09a1f7ecff4a6073dd654edab88656`,
8-entry manifest `43baefdabf358106c74280daf2f83007f593c796c5cbcd8f233e4bc82c13446a`.
Packet B: `/tmp/pi-m4-fixed-unit-prefix-20261128T002916Z/`, original report
`209fdb18dd94ad94164a54646261b1411548e87efba3d0a7d7f6f8eedcacd32e`,
52-entry manifest `10371c9bf9ddb5f9ff6352f7c25f3cfa28a71cc4f470c8db5b05dca913e9546c`.
B's accepted `report-v2.md` has hash
`7648d9fe40371fbb239fb1c5b5907c721462b37e5c0e4f746d288f5d8c058f06`;
the exact B-I1 diff is
`1a58f858ed9a7f0e470558710097363895838a394c51cce1be033c15b4fa1803`.
The full return is `AB-review-full.txt` in
`/tmp/pi-m4-post-grid-research-integration-20261128T0052Z/`, hash
`05583206d4fcf29b9f6d0089557f4eba9b183934eb8c75415afd44e4ca8381d1`.

Parent manifest verification f738e0 and the review independently matched all
original entries. The parent inspected both generic checkers; A's147,962 grid
and505,558 return assertions passed bdaf7e, and B's85,703 structural assertions
passed parent replay032b75. These finite checks compute no actual BBP data and
do not replace the universal arguments. A reuses archived PNT and remainder
inputs. B's source statements were assessed, not their complete proof chains.
No originality or external Lean match is claimed. The reviewer executed no
checker, build, probe, Git or network action. Both guide hashes match the
elementary integration review above.

### Exact initialized solenoid review

The same independent reviewer assessed packet C from00:56:55 to01:01:03 UTC,
before01:06:55, with early reassessment. It reconstructed the compactification,
continuity, lattice/circle projection, coboundary signs and exact initial fiber.
No defect was found. C-I1 clarified that the map is affine after conjugacy;
the original nonlinear skew map is only fiber-affine. C-I2 strengthened the
proposed next test from merely a non-power-of16 map to a non-virtually-cyclic
joint action, with scalar multiplicative independence and separate selected-
closure, measure and entropy obligations. Both exact repairs were independently
verified. C-Q1 retains control of the actual initialized orbit as open. C-Q2
retains the paper status of the reflected-zero input and absence of a new
Lean proof; neither the external source proofs nor that full input proof were
freshly audited.

Packet C: `/tmp/pi-m4-solenoid-reset-20261128T004236Z/`, original report
`3d0afcc11cf1bf86c2469a79c82a794e298cf89a6a7c4e2540bad3123f08ccde`,
18-entry manifest `d59a7b1d73b455f8aed31eb961ee669f1e771a57f7d724666034dadab5b9701e`.
Accepted `report-v3.md`:
`a349b7ff99c53dd4e914a1dd049c7244c8d6889847e39b71c0e6297ab30bcb8f`.
C-I1 and C-I2 exact diffs:
`97b8e15dfae2edaeacf2d17140c2379b6b1d45a638bd3f43e4ba4cbdcb7bd624` and
`79fcc17419b32f98b4e0b107191244d1ac8fff0ddd2ffc2ae52d6045816973ce`.
All original identities remained unchanged in parent bf46c2 and reviewer checks.
The full `C-review-full.txt` is retained in the integration packet, hash
`1a54f940a2a930bff070a1cca75311667d2ac37774c4e3830678f84dd6ffaec5`.
The reviewer read both complete guides and the retained publisher contracts;
the source's higher-rank, factor and measure hypotheses remain unsupplied.
No numerical check was needed for this symbolic discriminator. No actual
orbit data, new Lean code, Git/network action or delegation entered the review.


### Final seven-path integration review

The independent reviewer completed the exact changed-file review from01:03:43
to01:08:33 UTC, before01:13:43. No defect remained. I1 restored the positive
integer cutoff b>=1; I2 explicitly named the forward orbit of a/Q; I3 replaced
a universal-sounding precision phrase with the stated error-controlled
exponential scale. All three exact clarifications were independently verified.
Prior B-I1/C-I1/C-I2 remain resolved; every paper question retains its status.

The reviewer checked all22 frozen integration entries,78 original source-packet
entries,27 protected and11 unrelated identities, and the seven-file patch
against its baseline/proposed images. Original integration diff:
`9c417cc72ebc9bf3a85b864b17936bd86451d5f56e00fde371d11c3966f02100`;
manifest `44e9cc96091fca056fe75d18c2a99eff322d29568290cb80f017df2a4a3d3767`;
exact clarification diff `e12bd17985d5e06cab99c86ff4c1da73315d8139d5ca2171333fccf4a41bf77c`.
Full `integration-review-full.txt` hash: `eaea05996d153cafc81d21e54ad88148fdb4d75061107ebec943c51600e72375`.
The packet directory and seven owned paths are retained in scope.json.

Integration Q1 is discharged only by the caller's final affected documentation
and working/staged whitespace checks before publication; initial process tests
passed and no process source changed. Q2 actual visitation and Q3 paper/source
verification limits remain open as disclosed. No theorem, dependency, axiom,
permission or unrelated file changed. Both full guides and all read-only review
constraints were applied. This accepts the documented research findings only,
not V/M4. Final scope and publication receipts are retained outside the original
immutable manifest.


## Finite occupancy source test — 2026-11-28 UTC

This paper/source comparison follows the three post-grid discriminators. It
proves a finite word-location implication and evaluates a specific grid-count
certificate, without bounding actual first-hit times or adding Lean results.
`/root/fresh_visitation_consumer_critique` reviewed the immutable scratch packet
from01:05:59 to01:10:42 UTC, within its12-minute bound, with intermediate
reassessment. Both full adversarial guides, AGENTS and replacement constraints
were applied; their hashes are unchanged from the preceding review.

No defect was found. I1 explicitly defined A_k as a union of finite-prefix
half-open cylinders, with occurrences wholly contained in that prefix; it is
not an infinite survivor set. The exact sole repair was independently verified.
No additional question blocks this paper assessment. The actual selected-subset
occupancy estimate remains open. The reviewer reconstructed the finite lemma,
endpoint/wrap cases, Stoneham parameters, unscaled grid and forcing/state lcm,
method-cost algebra and exact capacity bound. It visually inspected source
pages2,6,7,8 and retained their limit quantifiers. PNT and prior arithmetic
source proofs were identified inputs, not freshly audited proof chains.

Packet: `/tmp/pi-m4-stoneham-location-20261128T004944Z/`. Original report:
`eb4b95bcaf95fd8078c3a01c3e6a916c48933569b86ee05947839423acb03781`;
38-entry manifest `703c2d6320fcc7a549c9b14a00b2ee4767cf5ba31e4e76c6e28695268402e953`.
Accepted report-v2: `f0dc5e90863307edea610ead341b5dab093563c98c1110490c3d7fa0690c3692`;
exact I1 diff: `8d3c8930035049710b6c5bd50cdc272624d0d8bef2199cb7aedc8812de6d4eb6`.
Full review `paper-review-full.txt` is in
`/tmp/pi-m4-hotspot-integration-20261128T0112Z/`, hash
`1750f316ccfe59fb257404ea8ec184edeeb3845bd8b630d4144700772e9bfffa`.
Parent756fc2 and the reviewer independently matched all38 original entries.
Parent inspected the generic checker and replayede2cb41:35,050 assertions
passed, exit0, with no actual BBP data. These checks are diagnostics, not
proofs. The reviewer executed no tests, probes, builds, Git/network operations,
writes or delegation. No originality or external Lean declaration is claimed.
Exact changed-file integration is complete as recorded below; final checks
gate publication. V/M4 remains open.


The separate five-path integration review ran01:15:39–01:17:58 UTC, with
intermediate reassessment. No defect or new improvement was found; I1 remains
implemented. The reviewer verified every changed hunk, all14 frozen integration
entries, the exact baseline/proposed correspondence and27+11 preservation
identities. Its Q1 requires the caller's affected documentation and working/
staged whitespace checks after outcome edits, before publication. The initial
93-file documentation check7f9ef3,38 process testsa4f95b and whitespace6ac694
passed. No Lean or process source changed. Paper/source limits remain unchanged.

Baseline: `210de58f5a1e407dc2329652e251f4de706f3888`. Exact five-path diff:
`e0f9c828051c0adf4e1883a02ea7a8f197ba8e224c7643dc67ec452f56678edc`;
manifest: `7520df467312c536d94532356f5e41448d75763a1c78c6238f284175bb4b1113`.
Full integration return hash: `f12c9ec8d43f88f3f160f1504ff20ec168dbceb1639b49af4368268836b4042b`.
The same integration directory retains scope, baseline/proposed snapshots,
validation and later final publication receipts outside the frozen manifest.
Both complete guides and the replacement procedure were applied. This accepts
research documentation, not V/M4.


## Finite-column functional structure — 2026-11-28 UTC

The exact finite-column Mahler systems and actual-germ obstruction are paper
research, not visitation results or Lean declarations. Independent reviewer
`/root/finite_log_independent_review` completed the original report and both
supplements from01:25:53 to01:32:31 UTC, before01:40:53, with early reassessment.
No defect or required improvement was found. The final supplement simplifies
the residue choice to rho=e mod17^d; it changes no claim or original artifact.

The reviewer reconstructed the cleared differential equation, unique-pole
nonrationality argument, exact four-component system and scalar order at most5,
zero-initialized interfaces, sparse-zero-run argument, and elementary pole
isolation/quantitative bound. The bound covers complex coefficients, leading-
zero polynomials, d=0 and h=0. L=floor((M-6)/8) is the last guaranteed
matching coefficient, not the first omitted index. Matrix invertibility is
over Q(z), not at z=0. No timing conclusion is inferred from growing degree.

Q1 retains the missing effective digit/occupation estimate and the absence of
an avoidance-to-functional-equation implication. Q2 retains the paper/source
limits: Bézivin, as stated by Bell–Coons–Rowland, supplies the all-integer-bases
claim, while the base17 nonrelation and quantitative degree bound are elementary.
The reviewer inspected the primary definition/theorem page visually and the
proof passage; the full external dependency chain was not audited. No claim
about another representation of pi as a Mahler value or originality follows.

Core packet: `/tmp/pi-m4-dfinite-mahler-20261128T010703Z/`. Report:
`680433b9ec656539c38029851c8748ae4e5c64840a035511f8a8a734e2220df7`;
25-entry manifest `c589d2af39bb7a42afe9191730f8081aad8a28c1edf4315422537982c1c22ad7`.
Final `pole-isolation-addendum-v2.md`:
`2755c4ee9e46d5088fa6f376d5c81e381ecbc3f0fdda5be5308239ed451f9c07`;
final supplement manifest `31c8d7ab88857e7bd7e61f59466bc7bc0bcc76fd5f3af393a2bab0f7735276dd`.
The earlier supplement and its manifest remain preserved. Parentb24ebd and
the reviewer matched all25 original,one earlier andthree final supplement
entries. Both initially encountered the older manifest's different key; their
schema-aware checks passed. This was a metadata-reader issue, not a failed
mathematical check. Parentfed177 replayed the inspected universal polynomial
checker successfully; it evaluates no actual prefix, denominator or digits.

The full `paper-review-full.txt` is in
`/tmp/pi-m4-mahler-integration-20261128T0130Z/`, hash
`2d6f6399f40bdccb85639c0e5cfcba51213fe7765e4679592dd9c3b265f759df`. Both complete adversarial
guides, current AGENTS and replacement constraints were applied. The reviewer
ran no checker, probe, build, extraction, Git, network or actual-sequence
computation. The original report, final supplement and caller replay have
distinct evidence roles. Changed-file integration and final publication checks
remain pending until recorded below. V/M4 remains open.


### Prior zero-estimate source follow-up

The same independent reviewer assessed the separate source packet from01:35:13
to01:38:38 UTC, before01:43:13, with early reassessment. No defect remained.
Source I1 clarified strict coefficient improvement for d>=1 and equality at
d=0; the exact sole repair was verified. Source Q1 retains the unspecified
constant C_d, absent finite-M numerical comparison and absent uniform control
in d. Source Q2 retains actual visitation and the lack of an avoidance
consequence. The source theorem's zero evaluation, holomorphic singleton
remainder, independence, derivative-row annihilator and uniform constant
hypotheses were all reconstructed, including coefficient agreement for h>L.

Source packet: `/tmp/pi-m4-mahler-zero-source-20261128T013018Z/`, original
report `ce8de541c5e2e21583e8959d84103f3bf2c8fd2bbcb2c7f812a095c363f7e298`;
16-entry manifest `45890341411272f3f5a85b2d81024035c66af0038067771923c4b074fe62b425`.
Accepted report-v2: `42e48368a4c0aaea9bc7113b43384525de6d2057b2fe72949733ec06d538d9e9`;
I1 diff `7713a68b0160f0054b143331cde5c817fcb3bd941948056889a74a06ee15c2a0`.
Full source-review return is retained in the integration packet, hash
`f95039e7eab632747e27a089be3760659125ef527de0fb29ec117aec4c6c5b15`. Parent e43eb7 and reviewer
checks matched the original16 entries; the core and supplements remain intact.
Fischler's assumptions/Theorem5 and nearby Coons contracts were visually
inspected; Zorin coverage was the retained extracted statement only. The
nearby Mahler estimates require different hypotheses and are not applied.
No full external proof audit, numerical constant, Lean proof or novelty claim
is made. Both full guides and the read-only replacement procedure applied.

### Final five-path functional-structure integration review

The independent reviewer completed the full integration review from 01:42:26
to 01:49:02 UTC, before 01:52:26. No defect remained. Integration I1 changed
the asserted five-dimensional span to a span of dimension at most five; the
reviewer verified the exact repair. Prior source I1 remains resolved, including
the d=0 comparison. No further material improvement was recommended.

Integration Q1 requires final affected documentation and working/staged
whitespace checks after these outcome edits. The initial documentation check
483ffd (93 files), process tests 59b944 (38 tests), and whitespace 5e0102 passed.
No Lean or process source changed. Q2 retains the missing visitation consumer
and unspecified source constant; Q3 retains the external source and unformalized
paper-proof limits. Neither question is discharged by this documentation review.

The packet is `/tmp/pi-m4-mahler-integration-20261128T0130Z/`, baseline
`5bbd0989e5baf49fc3251bccd740992b5c0835eb`. Frozen five-path diff:
`c08648b3ec11330358ac4e97ef4314747103a58c2e9d6cc6030c7bbe44dce2f0`;
16-entry manifest `7bbb460a8340526aae33b6703cfcee045d4c2cfa36a079b691df75f1b534fba4`.
The exact I1 diff is `877259f9a9a3f1ffde8ed138376691ee57a7341076503564db98bdba84d30cac`.
Full `integration-review-full.txt` hash:
`d65a55e3925b98c53da06e59af3cbcb902f816e0d2c61f07d9be47a60eeba972`.
The reviewer verified all original integration, core/supplement and source
entries, the five live postimages, and 27 protected/11 unrelated identities.
Both complete adversarial guides and the read-only replacement constraints
were applied. Final checks and publication receipts are retained outside the
immutable manifest. This accepts research documentation only; V/M4 remain open.

## Accumulated-prefix and skew-correlation tests — 2026-11-28 UTC

Independent reviewer `/root/finite_log_independent_review` assessed the parent's
unequal-frequency discriminator from 02:06:49 to 02:08:42 UTC, before 02:16:49,
with substantive progress before completion. No defect or required improvement
was found. Q1 retains the unproved actual fixed-frequency consumer; the generic
correlation substitution fails, but this is not a necessary obstruction for
every possible proof of V.

The reviewer reconstructed the inclusive-prefix identity, exact Cauchy form,
K*(K+1) endpoint cost, coefficient bound and uniform transport regime. It also
checked the archived rational comparison's zero seed, odd denominators, positive
forcing and leading decay, the uniformly growing shift range, monotone first
derivative, both summation-by-parts endpoints and negative frequencies by
conjugation. The losses of actual pole support, irrational period and denominator
growth are explicit. No actual data or numerical checker was used.

Packet: `/tmp/pi-m4-skew-correlation-20261128T0203Z/`; report
`47d0c7b95bf64a53d006da70a9c8263bcd780ba30d36bce7588771885ac68ebb`;
seven-entry manifest `370f852e9e961762898b92e09a2bc874fb38d82546c86d17dfd571d8ca293092`.
The full `review-full.txt`, outside that original manifest, has hash
`d5253b020184368b969c5030b6d8e598924fee0a5c7c0acb9122d1c2df3ef576`.
All seven entries were verified. Parent and reviewer visually inspected the
retained complete printed p.7 Kusmin–Landau statement/proof; its distance from
the integers hypothesis is discharged by the phase derivative lying between
-1/2 and a negative multiple of 16^k/N^3. The text extraction contained only
publisher metadata. Parent rendering used the existing Swift/PDFKit script
after unavailable pdftoppm and a failed image open; no installation occurred.

Both complete adversarial guides, AGENTS, replacement procedure and critic
constraints were applied, with unchanged guide hashes. The reviewer used only
read-only inspection, with no writes, Git/network, checker, build, experiment
or rendering. This is paper review, not production acceptance, a Lean proof,
an originality determination or completion of M4. The separate accumulated-
prefix source/bridge assessment and exact integration review follow below.

The separate prescribed-prefix source review ran 02:13:09–02:15:18 UTC, before
02:25:09. No defect or required improvement was found. Source Q1 preserves
the actual initialized fixed-frequency estimate and, for the specified prime
encoding, its O(log p) time range. Neither is supplied by the canonical graph
or the inspected bounds; another encoding or method is not excluded.

The reviewer checked harmonic and weighted-prefix statements and common-factor
proof steps, the constant-multiplier clock exclusion and complete-state cost,
the canonical graph's exact period p, the rational/clock theorem hypotheses,
and degree multiplicativity for rational identities. The source's bound being
at least one normalized is not a lower bound on the actual character sum.
Finite-field function equality, equality only on the selected orbit, additional
coordinates and unbounded-degree encodings remain outside the coordinate test.

Source packet: `/tmp/pi-m4-prescribed-prefix-source-20261128T015612Z/`, report
`7988254b8faebf2a9907a8a7b5f92355cfd5948b40b50d16fa8d3446a037a7fd`;
69-entry manifest `8db5c3f3c104e96991f55db9c9fcdee56d78703a96ec35bf4425fa8ace66816a`.
Parent 989b40 and the reviewer verified every entry. Full source review:
`/tmp/pi-m4-skew-source-integration-20261128T0212Z/source-review-full.txt`, hash
`9c7b7029e1cdacfc57e1ca131b05a5d230f1552463fe05c513251674f9f56311`.
Retained harmonic author text and Ostafe proceedings text supply those contracts;
no visual inspection of their unavailable PDFs is claimed. Other source pages
were read and selected pages visually inspected. The single-author preprint
and rational-source version distinctions are retained. The frozen transform
owner differed from its evolving live copy; this paper review excluded the live
changes, which require the separate integration review. Other frozen inputs
and the archived finite-log dependency remained intact.

Both full guides and all read-only replacement constraints were applied. No
full external proof audit, Lean theorem or originality claim is made. Initial
integration documentation e25da6 (93 files), process tests 771dca (38 tests)
and whitespace 601b06 passed. Only factual outcome records have changed since;
final affected checks follow the changed-file review before publication.

The full five-path integration review completed 02:18:20–02:20:28 UTC,
before 02:30:20. No defect remained. Integration I1 explicitly restored
"least period tau" in the triangular source contract, preserving the
distinct-state premise; the reviewer verified the exact sole repair. Q1
requires the caller's final affected documentation and working/staged whitespace
checks. Q2 retains both paper/source consumer questions and the stated encoding
scope. No review question discharges actual visitation.

Integration packet: `/tmp/pi-m4-skew-source-integration-20261128T0212Z/`,
baseline `fac00f2d16844ce7bdc7bd5c68d60175d7faa534`; exact frozen diff
`44308f4b7fa92aebc64dba55913950460a1960d17393f9959d1f4507f63df3d7`;
15-entry manifest `4e03b60eda47040a64817b65e9dfc24381da2059dee22f9f7202bb21e6792c40`.
I1 diff `04a962b0138ee79b5638eadd6af1ff0cc82790eb773e12425004a512332febdd`;
full integration return hash `b8f1c1f2db29724b2bef5cb74e039e5f5e74bd3741f3dadf8fafb2b69d89d195`.
The reviewer checked every changed hunk, original entry, repaired live postimage,
both full review captures and all 7+69 paper/source entries. All 27 protected
and 11 currently recorded unrelated hashes matched. An earlier preservation
check 128cae detected an unrelated Obsidian layout change; parent a313e5 inspected
it, and the current bytes were preserved in the scope snapshot and excluded
from the owned diff. No restoration or task edit of that file occurred.

Both complete guides and read-only constraints remained in force. The reviewer
separately checked the thirteen-pole non-coboundary archive distinction and
the four-pole coboundary used here; they are not the same comparison. Final
scope, checks and publication receipts are kept outside the original manifest.
This accepts only the stated documentation findings, not V/M4.

## Prime-dilation action test — 2026-11-28 UTC

Separate paper reviewer: `/root/finite_log_independent_review`,
02:57:21–03:00:21 UTC, deadline03:07:21. Both full current guides were read
and their hashes verified: Lean adversarial
`798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c`
and strategy/tooling
`c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b`.
The read-only replacement constraints applied; Carbon remained stopped.

Exact paper scope, against baseline
`4f3108c58d49640879a797dae8d5e4ce982bd61f`:

- `/tmp/pi-m4-dilation-action-20261128T024712Z/report.md`, hash
  `d9ce408acaa6b8d6e855adf5a073eb1716e9be5b63863ecec33ace372b127fce`;
  18-entry manifest
  `27ca53ff9e16c74a1d2c0582c4c57c9935556c8835128bc94964f4033f820d40`.
- `/tmp/pi-m4-prime-dilation-root-20261128T0251Z/report-v2.md`, hash
  `5b6db048783e7e79623b966b0306389b8939d12d3a6d49806c540ce9df9db68e`;
  original two-entry manifest
  `910f8da7338e386d59ddf07eeedd0360aeca523e0d2fed60e2a6a3da3e6ce9a2`
  and supplement
  `1452bbaf0094be13c7464600699f9001f56a77b7d4c50d3f9b48acfab788fe84`.
  Version2 corrects a receipt timestamp without changing mathematics or frozen
  originals; the clock observation remains caller evidence.

No defect or required improvement was found. Q1 retains the unproved uniform
continuity of the selected time-dilation rule; even that alone would not supply
the assessed commuting automorphism action. Q2 retains the distinct scalar17
circle-closure inclusion. Both are accepted as open research limits, not
discharged hypotheses. The ambient discontinuity example is synthetic and
does not refute continuity on the actual closure. The nononto-clock argument
does not refute scalar circle invariance.

The reviewer reconstructed the centered algebra including k=0, the compact
clock/CRT extension test, action law, nononto image and17-element solenoid
kernel. It inspected the retained Einsiedler–Lindenstrauss definitions and
Theorems1.2–1.3, Furstenberg pp.47–48 text and p.48 image, both reports and
relevant archived selector/conjugacy passages. Parent cec362 and the reviewer
independently verified all18+3 payloads. Full source proofs and the archived
analytic-selector argument were not freshly audited. No actual-orbit samples,
builds, probes, checker executions, network, writes or delegation occurred in
review. This is paper review, not Lean or novelty certification.

The full return is retained as `paper-review-full.txt` in
`/tmp/pi-m4-dilation-integration-20261128T0259Z/`, hash
`8f4569de0987a7b260335b02157b1857b5f45d492324b8c98e1c991565caed14`.
The separate five-path changed-file review and final affected checks remain
required before publication. No V/M4 result is accepted by this checkpoint.

The same separate reviewer completed the five-path integration review at
03:03:19–03:05:53 UTC, before03:13:19. No defect or material improvement
was found. Integration Q1 and Q2 preserve the two paper questions above;
neither is discharged. All14 frozen entries, live proposed postimages,
baseline/diff hunks, 27 protected/11 unrelated identities and the four-entry
unadopted backward-reset manifest were independently checked. The latter
supports its factual outcome only; its mathematics was not adopted.

Frozen integration diff:
`91cf1cbcd8db22a161d5158295b3a29f59e1b9fd06b8de66c36770adc13efb25`;
manifest `7a754f373d96df3cae1511317fed119b3ca248551c73629cf4eb9dcb87a913cd`.
The full return is `integration-review-full.txt` in the same packet, hash
`1db7a52b15985da0711761082667a12fb94a53fbab484beb61cc21589f7bf6e8`. Both
complete guides and the read-only constraints remained in force. Initial
documentation77a6a8, whitespace922e77 and preservation776efd passed;
the final factual outcome edits require affected documentation and
working/staged whitespace checks before commit. No Lean or process source
changed, and no additional source-proof audit is claimed.

## Prime-defect and exponential integrality — 2026-11-28 UTC

Separate paper reviewer: `/root/finite_log_independent_review`,
03:13:01–03:14:27 UTC, before its03:18:01 midpoint and03:23:01 endpoint.
Both complete current guides were applied and their unchanged hashes verified:
Lean adversarial `798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c`
and strategy/tooling `c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b`.
The read-only replacement procedure applied; Carbon remained stopped.

Exact paper scope: `/tmp/pi-m4-dwork-prefix-test-20261128T0305Z/report-v1.md`,
hash `1a3e065937279641143e4a458b05cb8f6ca6a555b6bba8fe04de1de4d6f1b583`;
16-entry manifest `ccf460c7c06b1ef317afdefdd46d088889a92c4a8d2b1354a132ed7f3cf1a149`.
No defect or required improvement was found. Q1 retains both missing
requirements for a replacement integral object: integrality and an explicit
map preserving the selected canonical carry path. It is an open research
limit, not a discharged hypothesis or a claim that every replacement fails.

The reviewer reconstructed the first-pole valuation, exponential coefficient
and factorial argument, exact F_0 identity, integer-subtraction scope, carry
telescoping identity and every tail quantifier. It checked the divisor-pairing
bound, finite-support/periodicity implication and Euler-product equivalence.
Parent d9bd89 and the reviewer independently verified all16 entries.

The retained sources are Pomerat--Straub Corollary4.2 pp.8--9 and
Byszewski--Graff--Ward Theorem2.5, Lemmas2.6/2.8 pp.1268--1270. Both readers
visually checked the former pages and the latter pp.1269--1270. The missing
`1+` in the first source's Eq.(12), and inconsistent summand index in the
second source's Lemma2.8 proof, are visible in the PDFs. Direct correctly
indexed arguments avoid dependence on those typographical defects. No full
source-dependency audit is claimed. The public Lean catalogue is unverified
formalization evidence; no proof body or build was inspected. The local
library search is expressly narrow, not a nonexistence result.

Python urllib failed on certificate verification; ordinary curl succeeded
without disabling verification or changing permissions. Publisher HTML find
timed out; the institutional publisher-PDF copy supplied the inspected Dold
pages. No dependency or tool was installed. Reviewer retrieval/search history
remains caller evidence; review used no network, writes, Git, builds, probes,
checker executions, actual-sequence census or delegation.

Full return: `paper-review-full.txt` in
`/tmp/pi-m4-dwork-integration-20261128T0316Z/`, hash
`9880626a6ea29bdc758d35a5395e72e4ae5e2d8a150fa17c4c93c08f330e925b`.
This is paper/source review, not production acceptance or Lean certification.
The separate three-path changed-file review and final checks gate publication.

The same separate reviewer completed integration review03:19:53–03:20:39 UTC,
before its midpoint. No defect or material improvement was found; Q1 retains
the paper's replacement-object obligations. All10 integration entries, the
three live postimages, baseline/diff hunks, 29 protected/11 unrelated hashes,
16 paper entries and the full prior return matched independently.

Integration packet baseline: `c16b2c7fa3518ace0d32f77f3f1e3e929cbec694`;
diff `eabd9e6ff0a4c7a7dfe67b76764f881f8345a1f421f25e86da1326e4645de79d`;
manifest `264ab77f2ac253808c951ce53d739aa892fc42aacc79bdb3959d9e4c9b0285a4`.
The full integration return is retained in the same packet, hash
`7244b17d50d1d36123d29999e9adc7437bf7b0b9345f26fc1780b639284bf201`.
Both full guides and read-only constraints remained in force. Initial
documentation3d097a, whitespace9b0d49 and preservationb174d3 passed.
Final factual outcome edits still require affected documentation and
working/staged whitespace checks. No additional mathematical claim or
source audit follows from this integration review.

## Arctangent primitive timing — 2026-11-28 UTC

Separate paper reviewer: `/root/finite_log_independent_review`, assigned
03:43:35–03:53:35 UTC, first clock03:43:48, completed03:47:44 before its
midpoint. Both complete current guides were applied: Lean adversarial
`798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c`
and strategy/tooling
`c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b`.
The read-only replacement procedure applied; Carbon remained stopped.

Exact original scope: `/tmp/pi-m4-cf-height-20261128T032657Z/report.md`,
hash `df683654618953afa1f276e8f501b7e97b73655c0ad15f5e6d03f3b80fe96b8a`,
46-entry manifest
`5408b3add98b2cf620a86ca3eecd0b2a8825807a1b5739914e1f0c40955747e8`.
Parent451f93 and the reviewer independently verified all46 entries.

- D1, resolved: the claimed retention for every prime p>m failed at m=1,
  p=2. The proof and statement now require an odd prime. The review checked
  this boundary directly from definitions, without a convergent census.
- I1, resolved: the transient and period now explicitly concern
  fract(16^t a_m/q_m), distinct from the raw absolute-error comparison.
- Q1, open at this review: the exact gcd formula and the available content
  bounds do not establish the proposed radical-size timing criterion. The
  bound on radical plus transient supplies a necessary extra-input
  requirement, not a late-traversal conclusion.

The focused repair is frozen separately in
`/tmp/pi-m4-cf-repair-20261128T0347Z/`: report-v2 hash
`8d1cab31ec42f5ed72ad09c158fe20c605ae6715d3206950f5c9ca8784a81e0e`,
repair diff `be9854068c5d358d3f4d56f5691d5a0f477cd931d9b130f7ef5f7c43f3b3b4e5`.
The reviewer verified both entries, the exact D1/I1-only comparison, and
preservation of the original packet.

The independent reconstruction covered Legendre normalization, the signed
error before absolute values, orthogonality, two-sided error and shadow
endpoints, integer pair/evaluation gcd, corrected prime retention, exact
transient, period/traversal endpoints, and the direction of the source's
factorial-reduction theorem. The relevant retained DLMF formulas, Bala
pp.2–4 (p.2 visually), Ben David et al. conventions/Theorem5/Conjecture2,
and Wang Proposition4.2 were inspected. The error proof does not depend on
Wang's rate citation. No complete source-dependency or PNT proof audit was
performed; none of this is a verified external Lean proof.

The source worker's default Python HTTPS verification failed; ordinary curl
succeeded without disabling verification. Two guessed scalar DLMF TeX URLs
returned404; the full HTML supplied the equations. An overrequested sixth
PDF render failed after producing the five available pages. These retrieval
limits are retained, not treated as mathematical failures. Root visually
checked Bala p.2 and read the exact factorial-reduction convention and
theorem. No installation or permission change occurred.

Full return: `paper-review-full.txt` in
`/tmp/pi-m4-cf-integration-20261128T0349Z/`. Review used only read-only
file/shell/hash/image inspection: no Git, network, writes, builds, probes,
checkers, rendering, delegation or actual-sequence census. It does not
certify production integration, originality, Lean, or V/M4. The separate
follow-up arithmetic claim and changed-file integration remain review gates.

The same separate reviewer completed the new small-prime/order-consumer
paper review03:55:10–03:57:33 UTC (first clock03:55:20), before its midpoint
and04:03:10 deadline. Both complete guides and all read-only restrictions
remained in force. Exact scope:
`/tmp/pi-m4-cf-small-primes-20261128T034440Z/report.md`, hash
`1316136ce2195800b263833bf4fa6047f72a41582290c71c3f440b2e313670b2`,
20-entry manifest
`9ad4734b3c9790c9108793541d0a346ee52269b32a309b93e1cda71103ea7298`.
Parent d06e9e and the reviewer independently verified all20 entries. The
captured CRT owner matched the live owner; its bound was reconstructed.

No defect or material improvement was found. Supplement Q1 preserves the
missing initial word-location estimate. Supplement Q2 preserves the absence
of a bound at every index and the unresolved earlier radical criterion.
These remain open. The new consumer partially advances original Q1 by
settling full-period timing on G through prime locations and orders; it
does not silently claim the earlier criterion was proved.

The reviewer reconstructed the generating-series congruences, valuation-one
criterion, backward nonvanishing, adjacent-pair/PNT quantifiers, fixed G,
and divisor-count contradiction. The proof uses the same G for every fixed
K; only the eventual threshold may depend on K. The exact period of the
primitive circle orbit and comparison with the number of available shadow
indices were checked separately from first visits.

Cullinan--Hajir Theorem6.1 pp.11–12 was read, with p.12 visually checked
by the source worker, parent and reviewer. Its congruence has no
irreducibility or Stieltjes-conjecture premise. The required specialization
is also proved directly. The DOI redirect failed through the web tool;
the author PDF succeeded. No historical source chain, unrelated Galois
result or PNT proof was audited. Full return: `supplement-review-full.txt`
in the same integration packet. No actual convergent/orbit census, numerical
checker or Lean work occurred. Changed-file integration remains required.

The same separate reviewer completed the three-path integration review
03:59:25–04:00:57 UTC (first clock03:59:36), before its midpoint and
04:07:25 deadline. D1 and I1 were verified repaired in production; no new
defect or material improvement was found. Integration Q1 preserves the
first-word question; Q2 preserves complementary indices and the unresolved
crude radical criterion. All12 frozen entries, live postimages, before/after
diff hunks,30 protected/11 unrelated hashes,46 original paper entries,
two repair entries,20 supplement entries and the3/4 unadopted packet
entries matched independently. The unadopted packets support factual
outcomes only. No additional source audit or mathematical adoption follows.

Baseline `b400d754d9117cb7e4b651e337fc8bbec10f9fe7`; frozen integration
diff `925baf3631d216f6d787bad4b5c94f909b6067eb1b25deb54061bad878e3c084`;
manifest `9f409c9442d9536681509ee59802a0c2990c772872f09bcdbc614290fd96b81f`.
The two full paper-return hashes are
`f67ce99bcde1f7e7fdc0991d1433c15c48f99c3712d389f1ab750ee1ff6feaf6`
and `aaa3cb8b37fb92940a6e4cf96816852996e63f670fb96ac425c488d63bb4aea7`.
Full integration return: `integration-review-full.txt` in the same packet,
hash `364f8596707c95c6a237e420e3efc0ffdbdc51bf8d76722f0a48729034d27e70`.
Both complete guides and read-only constraints remained in force. Caller
documentation5734d3, whitespacee4e60a and preservation194517 passed;
final factual outcome edits require affected documentation and working/staged
whitespace checks before commit. No Lean or process source changed.

## Compact discovery-map repair — 2026-11-28 UTC

Scope: the short current section of `docs/m4-handoff.md`, plus factual
outcomes in the log and this review record. No mathematical owner, Lean,
dependency, workflow rule or target changes. The demonstrated issue is the
fresh reset's rediscovery of the already recorded Bernoulli counterexample
while the compact map lacked its logarithmic-constraints pointer. The repair
also points to the reviewed integrality, dilation and arctangent boundaries.
This is navigation maintenance, not a claim of measured research improvement.

The unadopted source-fit and reset reports support their factual outcomes
only; their mathematics and source-status observations are not adopted.
The separate review will check exact scope, fidelity to the existing owners,
links, publication receipts and protected/unrelated preservation. Both full
adversarial guides and the read-only replacement procedure apply.

Separate reviewer `/root/finite_log_independent_review` ran04:18:45–04:21:22
UTC (first clock04:19:01), before its midpoint and04:24:45 deadline. Both
complete guides retained the hashes recorded in the preceding cycle.
No defect was found. I1 requested a direct link to the generating-function
automaticity counterexample; the pointer-only repair was verified. No new
open question was introduced, and all existing V/early-visit limitations
remain unchanged.

Exact packet: `/tmp/pi-m4-discovery-map-20261128T0418Z/`, baseline
`746fef9aa33e928322acf4da688422220e0b39fd`, nine-entry manifest
`85ae8721a0d72b00e059f14f7ef67b394e6daa6dbbe7de3e791d35e6d90b38b4`,
diff `5c20795f4d44d6a30ba36853dadd9fcf2aeb0973688e7c1df0cb6d25ac308407`.
Repair diff `06d73c5917e55a1f7e87b1eaf09f643ef11fcc6efa9221ebefff0883307b1676`;
repaired handoff
`44ea49fffa109bea5fce0068d0594071d9111db7821b3ab60242ce1257104ced`.
All nine original entries, three original postimages, exact hunks,
30 protected/11 unrelated hashes, seven unadopted source-fit entries,
reset-report identity and two repair entries matched independently.
The first repair-hash reader assumed a list schema; a corrected read-only
reader verified the actual dictionary. No artifact or mathematical check
failed, and the original packet remained unchanged.

The full return is `review-full.txt` in that packet, hash
`22a0302412d53b4c753fcfe6a6fd18a9956d5da108082506e1c24bd19ac898a2`.
The reviewer checked owner fidelity and exact links without Git, network,
writes, builds, probes, checkers, rendering, installation, delegation or
census. Caller documentationafca8f, whitespace0dab37 and preservationa47914
passed; final affected documentation and working/staged whitespace checks
still gate publication. No source proof or new mathematical claim was adopted.

## Rational-affine late-visitation formalization — 2026-11-28 UTC

Scope: new `PiDisjunctivity/AffineOrbit.lean`, its library-root export and
`Test.lean` audits; the mathematical owner, proof-plan/blueprint support
contract, log and this review record. Baseline
`b441c397ca9120cb760b852d332b121104d3bb9c`. No existing definition, theorem,
pin, dependency, permission, workflow rule or V contract is changed.

The principal theorem preserves universal arbitrarily late interval visitation
under x -> r*x+s for all real x and rational r,s with r nonzero. It does not
assert normality preservation or visits of pi. The explicit BBP phase consumer
uses the inclusive prefix and existing split; forced-entry vanishing-error
transfer remains outside this formalization. Ordinary closures, finite torsion
and finite-kernel images carry the mathematical argument. No project-specific
axioms, new definitions or external Lean libraries are introduced.

Parent scratch replay, production root-chain build, explicit root consumers
and all14 actual axiom inspections passed. Every new theorem has the exact
permitted three dependencies. Test.lean adds full type checks, guarded actual
axioms, endpoint/negative-scale/rational-avoidance checks and the BBP consumer.
An initial successful Test run warned about unused proof-binder names in the
type audits; the names were corrected, and a warning-free rerun passed.
The unadopted discovery packets support factual outcomes only, not mathematical
adoption or newly verified source contracts.

Separate reviewer `/root/affine_independent_review` completed the exact-diff
review before the parent clock05:04:37 UTC, ahead of its05:06 progress and
05:11 completion bounds. The assignment followed the parent05:00:58 clock;
no more precise reviewer clock is asserted. Both guides were read in full
and their recorded hashes verified. No defect, nonblocking improvement or
blocking open question was found; there are no D/I/Q items requiring repair.
The existing forced-recurrence transfer, normality and V limitations remain.

Packet: `/tmp/pi-m4-affine-integration-20261128T0453Z/`. The frozen22-entry
manifest is `347729b3dab98415f95ccfebfb401afa8173375ee2965bcc2d33f1fa0adebeb2`;
diff `f13e1ee22c7eaf06e719a185cbd8c00839ba5daac125a87fd4bd96b387a4c9c1`.
The full return is `review-full.txt`, hash
`13c75ebb8bb2db58026784c515757159ce25beac2eaf2f0e43d2ddba02470148`.
The reviewer independently matched all22 entries, eight live postimages,
135 protected and11 unrelated identities, and the three unadopted report
identities/outcomes. It inspected the BBP interfaces and central Mathlib
statements, including finite nowhere-dense unions and integer-multiplier
kernels. It performed no Git, network, writes, builds, probes, checker runs,
installation, delegation or actual-orbit computations.

Caller full build864ff9/6f5010, repaired Test c39343/779874, root consumer
fc967a/b0cb5c, documentation3388aa, staged whitespace580bdd and empty
pin/formulation diff826f8b passed. Review-completion edits change factual
status only; Lean sources and audit contracts are unchanged. Affected final
documentation, whitespace, scope and exact-stage checks still gate commit.

## Affine restart pointer and discovery outcomes — 2026-11-28 UTC

Scope: the compact current section of `docs/m4-handoff.md`, factual outcomes
in the research log and this record. Baseline aa4dc11. The accepted affine
module, root export, audits and mathematical owners are unchanged. The pointer
states the exact support boundary: universal late visitation invariance and
the pure BBP phase consumer, with no normality or actual-visitation claim.
Three unadopted inquiry packets support factual outcomes only; their
mathematics, source proofs and checker results are not adopted.

Separate reviewer `/root/affine_independent_review` inspected05:23:42–05:25:18
UTC, before its05:27/05:30 progress/completion bounds. Both complete guides
were reread and their existing hashes verified. D/I/Q categories contain no
items requiring disposition. The reviewer matched owner/theorem/BBP-consumer
fidelity, publication facts and every stated outcome without adopting the
unreviewed inquiry mathematics.

Packet `/tmp/pi-m4-affine-handoff-20261128T0522Z/`, baseline aa4dc11;
nine-entry manifest `01728298515251f7ac5604a8c015a6cb41e8a4317287af7639725cb83b90b8b1`;
diff `e8674d1bbfb75111d7359e311f5e5ad95ea2d94e9a8de705f588b693924994a2`.
All nine entries, three live postimages,140 protected and11 unrelated
identities, three unadopted report hashes and ten provenance entries matched
independently. The full return is `review-full.txt`, hash
`d0e241c0c4b911a48632b802c9c9bac32b550b1cf35dc7026cff19731d9808f2`.
Caller documentation95ff04, whitespace07f002 and preservation188a97 passed.
The reviewer made no writes, Git/network calls, builds/probes/checker runs,
installation, delegation or actual-orbit census. No new formal or paper
theorem is proposed; factual review-completion edits require affected final
checks before publication.

## Forced-entry late-visitation formalization — 2026-11-28 UTC

Scope: two generic signed-error lemmas added to `OrbitCriteria.lean`, the new
`BBP/RationalEntry.lean`, root export, exact audits and accompanying mathematical
status in the plan, blueprint, generating-functions owner, handoff and log.
Baseline278e355; ten owned paths in
`/tmp/pi-m4-forced-entry-integration-20261128T0542Z/scope.json`.
The fixed original recurrence, coefficient, inclusive prefix, formulation,
dependency pins and all earlier theorem statements remain unchanged.

The claimed result is an equivalence, not a visitation proof. A vanishing
signed perturbation preserves all late open-interval visits in both directions.
The actual BBP obligation at n+1 is equivalent to the pure pi orbit contract.
The new raw evolution has proved t_0=e, t_(j+1)=16*t_j+A(N+j+1), exact tail
identity and original-entry offset. For one fixed rational e at fixed N,
its full fractional-part visitation contract is equivalent to V. All endpoints
and thresholds are retained; no individual-target or varying-entry conclusion
is claimed. The paper bridge was previously reviewed; this scope supplies
its remaining kernel-checked transfer component, not the full fixed-column
normality argument or M4 acceptance.

The worker's five-entry immutable manifest and all134 protected plus11 unrelated
identities matched. Parent root-chain build f4f514/287409, early root consumer
697c04/fc7f81, full build07baa3/582567 and native diagnostics passed. All nine
public theorem axiom queries return exactly propext, Classical.choice,
Quot.sound. Exact types, the exposed definition equation, nine guards and
four boundary/offset consumers are in Test.lean. The initial audit-generation
error4700e9/c9a50f was repaired without changing proof sources; repaired Test
7de247/0daba9 passed without warnings. Process tests f56a7b, documentation805f82
and pin/formulation diff362dd9 passed. Final staged/scope checks remain required.

The entropy and exact-value reports are cited only for factual discovery
outcomes. Their mathematics, source proofs and candidate comparisons are not
adopted by this scope. Separate reviewer `/root/forced_entry_independent_review`
inspected05:48:29–05:50:57 UTC, before its05:53/05:58 bounds, using both complete
guides at their recorded hashes. Defects, nonblocking improvements and open
questions are all empty; there are no recommendations requiring disposition.

Frozen diff `3ea38ef54cc058c6e53e55daae1ebf821df8598fbed154fe96bc37fc791e9ce2`;
23-entry manifest `f451194e869f0111da0e27f45253f3bac4115224990337a9e37f40499eb53bfc`.
The reviewer independently matched all entries, ten live postimages,
134 protected and11 unrelated identities and both discovery-report hashes.
It inspected the full proof/consumer/status scope and retained caller execution
receipts as such. Full return `review-full.txt`, hash
`8de2e53a4c15364ee9655580149d3574276678a0ee1a3f24943eb462ce6f6776`.
No Git, network, builds, probes, checkers, writes, installations, delegation or
actual-orbit census was performed by the reviewer. The whole review cycle
had no D/I/Q items. Post-review edits record factual completion only; the
reviewed Lean sources and audits are unchanged. Final affected checks gate commit.

## Actual column resonance — 2026-11-28 UTC

The exact sketch asserts nonnormality of X=C_1+9*C_9 for the actual r=1
columns with cofactors1 and9, hence failure of their joint equidistribution.
It asserts no nondensity, no failure of disjunctivity, no pi digit conclusion,
and no contradiction with normality of the complete fixed T_M. The proof is
elementary symbolic divisibility and a positive tail bound, independent of the
earlier individual/fixed-sum normality source inputs. Nearby cyclotomic work
is acknowledged without an originality claim or direct eighth-grid application.

Separate reviewer `/root/affine_independent_review` read the supplied sketch
05:56:25–05:58:12, before its06:00/06:05 bounds. It applied the argument-critic
skill, replacement procedure and both complete adversarial guides at the
previously recorded hashes. The reviewer reconstructed every exponent and
sign, the all-k binomial divisibility, integer prefix, strictly positive tail,
block count and first-cell frequency, and the integer torus-map consequence.
Defects, nonblocking improvements and open questions are all empty; no D/I/Q
disposition is outstanding. Paper review is not kernel certification.

Sketch packet `/tmp/pi-m4-column-resonance-20261128T0549Z/`:
report `63368b09b2983be53ce4bab804a4425febb09818b999d6ebf51b21ad4d50fcd2`;
manifest `7066241f58beb260af04080d4796fa924d5dfdab3d027d4a3bb09741119d6107`.
The reviewer matched both and all three recorded source-text hashes. Full
return `review-verbatim.md`, hash
`ed0f1e6a604b22145a57b0326fec049c56964bcd386be40f8673b645c1c9f114`.
An additional plain-text transcription is retained separately; the displayed
hash identifies the complete Markdown return. No Git, network, builds, probes,
checkers, writes, installations, delegation or actual census was performed.

Production scope: the new subsection in `docs/m4-fourier-windows.md`, factual
research-log outcomes and this review record, baseline4fa0f76. All Lean sources,
theorem contracts, pins and earlier accepted arguments are unchanged. Packet
`/tmp/pi-m4-column-resonance-integration-20261128T0600Z/` retains the exact
three-file diff, before/after files and protection hashes. The separate integration
review ran06:03:32–06:04:27 UTC, before its06:06/06:10 bounds, with no D/I/Q
items. Both complete guides were reread at their recorded hashes. All nine
frozen entries, three live postimages,141 protected and11 unrelated identities
matched independently, as did the sketch, full sketch review and publication facts.
Diff `ff723edaa25eb8cd51e88e94accee1e30ec32212027f7d58efc3d13449c8d22e`;
manifest `6e252de804fbba29baad542c51edd98dee6dd52b96d620bcad1088d97ac9d5c2`.
Full integration return is `review-full.md`, hash
`6113a3ed1708fe640a5ed3197f3bd956d57a0b80d92af7e3d2c5a75c73e8b077`.
Caller documentation
e33795, working/staged whitespace7c1c85/d15eac and preservation eb06a4 passed.
The reviewer performed only read-only file/hash inspection, not the caller's
execution checks, Git or remote verification. Both review stages had no defects,
improvements or open questions. Only factual review completion follows this
frozen diff; final affected checks gate publication.

## Actual dyadic modular shadow blocks — 2026-11-28 UTC

The sketch proves exact near-integrality of16^j*E_(2^s) for the stated
separated blocks j=h(s+3)+v, with negative error below2^(-s/4). Its consumer
retains the actual inclusive prefix, original initialization, one-sided
interior margin and N+j+1 recurrence index. Selected-time target hits remain
unproved. The paper proof supplies no Lean, normality, originality or V claim.

Separate reviewer `/root/affine_independent_review` inspected06:21:01–06:23:41
UTC, before its06:26/06:30 bounds. It applied the argument-critic skill,
replacement procedure and both complete guides at hashes
`798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c`
and `c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b`.
The independent reconstruction covered the positive measure, all-order strict
moment/remainder bound, exact integer clearing, sign, parameter bounds,
nonvacuity, block geometry, conditional consumer and original anchor mismatch.
The review has no defects, nonblocking improvements or blocking questions;
there are no D/I/Q recommendations awaiting disposition. The first open
implication toward V is exactly the displayed selected-time hit premise.

Report `/tmp/pi-m4-modular-shadow-20261128-0609/report-v1.md`, hash
`99e7056e00299d572eb4f91fdd62c30bb16e2b8c0acc7c683a47093222f54a89`;
four-entry manifest
`797f536951fdb04d9e71a9854c9c2a868ce1a44d8f5d615b2034d6e5901c8902`.
The reviewer independently matched every entry and read the entire checker
and saved output without executing them. Parent checker0d6868 passed the
32/32/797 symbolic diagnostics; these finite checks are not the universal
proof. Contextual Gregory-tail references were not source-proof audited or
imported. Full returned review:
`/tmp/pi-m4-dyadic-shadow-integration-20261128T0622Z/sketch-review-full.md`,
hash `b3d5054c45cd24d56bc011407fe3e14f5c96092a56cb94dfa77e07e5739175ff`.
No reviewer writes, Git, network, builds, probes, checker execution, installs,
delegation or actual-state census occurred.

Production scope is the mathematical owner, compact plan/blueprint/handoff
contracts, factual research log and this record, baseline61837e1. All Lean,
pins and previous proofs remain protected. The six-path packet is
`/tmp/pi-m4-dyadic-shadow-integration-20261128T0622Z/`; separate integration
review and affected checks remain pending. The compatible-grid extension below
has now completed its own paper criticism and joins the same integration scope.

### Compatible actual dyadic grids

The same reviewer inspected the separate frozen compatibility packet
06:29:08–06:31:45 UTC, before its06:34/06:38 bounds. Both full guides, skill,
procedure and actual generic Lean theorem bodies/types were read again.
No defects, nonblocking improvements or blocking questions were found; all
D/I/Q categories are empty. The review reconstructs the unique high17 pole,
noncancellation, nearby dyadic existence, enlarged existing cover, actual
reduced numerator and complete-period contract. It also checks the exact
odd-part formula and explicitly retains the selected-time intersection gap.
This paper review is not a Lean or production-diff check.

Packet `/tmp/pi-m4-dyadic-grid-compatibility-20261128-0622/`, report
`57134a94c5a024ba5d6608fd534980f43e0077d19e8d0da643931c466d334ef6`,
three-entry manifest
`fc59185fac0dc8315eb38d95c0b659cf329738f4409219bc5fea16d131fb2513`:
all entries and the unchanged original shadow report matched independently.
Parent e79413 passed130,816 abstract cutoff checks and288 synthetic rational
identities; the reviewer read but did not execute the checker. Full returned
review `compatibility-review-full.md` in the production packet, hash
`4ebae497864aee9e3f6bc5302278bdc72d9a1b292278b15615f7bfc91ea1c53e`.
No reviewer writes, Git, network, builds, probes, checker execution, installs,
delegation or actual-state census occurred. Both paper review stages completed
without requested repairs or recommendations. Separate exact-diff review and
affected final checks still gate production publication.

### Production integration outcome

Separate exact-diff review by `/root/affine_independent_review` completed with
no D/I/Q items. Recoverable clocks are06:37:59–06:39:38 UTC; a truncated
broad read was replaced with narrow reads before completion. Both full guides
were reread at their recorded hashes. The full returned review is
`integration-review-full.md` in the production packet, hash
`c790e84febd26c0bcc77d593ade701d6cf1246beeb1a221451aeb154cf9f5adc`.
Frozen diff `d62149eae8c2c7b39813cb6d9c56ab8410e54b693b4c3bd604c6569654726bc6`;
17-entry manifest
`744e61e44349d2e30a4578d0e7c3712fb1607b321132de58b652fe6d65b2a538`.
The reviewer independently matched all entries, six live postimages,
138 protected and11 unrelated identities, both full paper-review captures,
publication facts and the unadopted inquiry's factual outcome. It reconstructed
every diff hunk against its before/after files using read-only inspection.
Caller documentation287a0c, whitespace3b803e/640d7b and exact-stage/preservation
9eb9c9 passed. Git/remote and executable checks were not independently run by
the reviewer. No writes, network, build, probe, checker execution, install,
delegation or census occurred. All three review stages are complete without
requested repairs; post-review edits record factual outcomes only. Final
affected checks gate publication.

## Nearby-dyadic grid formalization — 2026-11-28 UTC

Scope: the new BBP/DyadicGrid.lean module, root export, exact Test audits,
and compact owner/plan/blueprint/handoff/log evidence. Baseline7923f1b; nine
owned paths in `/tmp/pi-m4-dyadic-grid-lean-integration-20261128T0643Z/scope.json`.
All existing definitions, theorem statements, dependency pins and the actual
initialized recurrence remain unchanged. The accepted paper argument is the
compatible-anchor extension reviewed above; its analytic shadow component
is not part of this formalization.

Eleven public theorems establish nearby-anchor valuation, denominator
multiplicity/decomposition, actual-prefix grid witnesses and strict complete
period discrepancy, dyadic existence with unbounded exponent, and the
fixed-word consequence. All bracket and enlarged-sieve hypotheses remain
explicit in the general lemmas and are discharged by the existential family.
The actual reduced numerator is retained. No visitation, normality or small
modular-error premise is hidden in a definition or theorem parameter.
The complete-period word result is about rational prefixes at2^s, not pi.

Worker packet `/tmp/pi-m4-nearby-anchor-lean-20261128-0632/` froze06:43:07.
The ten-entry manifest
`6e8101d0a869b93f48701cdd2d1fd39d1484697cd92539a068497d77f5cf6780`
and all entries matched in parent d8f6b2. The production module is byte-identical
to candidate hash `8917e301b35c7d90e4a96367ce9a2f6c368365f3a059c2a7475ed51d31fc32cc`.
The root-chain build8633db/0c31ad and early root-only audit005141/77b160 passed.
Test.lean contains all eleven complete types and actual guarded axiom lists,
plus six consumers invoking the new theorems at zero/full-grid translations,
first/last cells, the empty word and arbitrary all15 words. Each axiom list
is exactly propext, Classical.choice, Quot.sound. Native diagnostics were clean.

Full build6867e8/d0744b, Test0e8cb7/7db5e0,38 process tests37b1c6 and empty
pin/formulation diff1d2634 passed. All136 protected and11 unrelated identities
matched94fc2b. The completed placement inquiry supplies only a factual negative
discovery outcome; its mathematics and source analysis are not adopted. New
comparison-model and analytic-contract inquiries remain separate scratch work.
Independent exact-diff review and final affected checks are pending.

Separate reviewer `/root/dyadic_grid_independent_review_0649` inspected
06:49:21–06:51:56 UTC, before its06:56/07:01 bounds. It read both complete
guides at the recorded hashes, the complete705-line diff, all eleven proof
bodies/types and six boundary consumers, and the relevant existing dependency
interfaces. It found no defects, warranted nonblocking improvements or blocking
questions; no D/I/Q disposition is outstanding. The whole review cycle required
no repair. The first unsupported implication toward V remains selected-time
target placement, and the analytic shadow proof is outside this Lean scope.

Frozen diff `0bbf0a92bd9ab5d27345a99b9824300a2b6ae828fb7e095017f58acb1fce52af`;
21-entry manifest
`3e2fcfc10eb5fc14036a186dd0c21c1ad22d51df98a7028adb6203579ef2bbc9`.
All entries, the nine production postimages and all ten worker entries matched
independently. The full returned review is `review-full.md` in the integration
packet, hash `aaed195ea798d8d96ce2e13ad40f29ae695dcf2b6c4f055a97d2348ff3c636bc`.
Caller documentation64e04a, working/staged whitespace8e2c30/9440a2 and
exact-stage/preservation a096dd passed; parent checkpoint6d726b rechecked all
136 protected and11 unrelated identities. The reviewer retained builds,
diagnostics, executable checks and protected-file preservation as caller evidence.
It made no writes, Git/network calls, builds, probes, checker runs, installations,
delegation or actual census. Review is complete; subsequent edits record factual
completion only. Final affected checks gate publication.

## Combined-resource comparison — 2026-11-28 UTC

Scope: the existing thirteen-pole F, its positive assembled tail measure,
all-order integer clearing, unchanged shadow blocks, odd denominators and
common-anchor complete-period grids, and the selected-time miss. The constant
remains32/21 and pi's irrationality excludes it. This is a paper diagnostic
of the two resources alone, not a result about actual target placement.

Separate reviewer `/root/dyadic_grid_independent_review_0649` inspected
07:01:02–07:03:29 UTC, before its07:07/07:12 bounds. It read both full guides,
the replacement procedure, pi-argument-critic, the complete report/checker,
inherited model and Borel derivations, actual-shadow contract and relevant
Lean interfaces. It found no defects, warranted improvements or blocking
questions; no D/I/Q item remains. The rational comparison leaves the need for
additional actual-BBP arithmetic explicit. No sketch repair was required.

Report `c5be0b1372c287d7189d1df6de96487213863a7c2020fff024ec5c79dc6592f0`,
checker `89d38bf8c9bf69335d14a1f9935df869868f28aacd8a35d4d392686f6756ef10`,
output `81a6f045b15435915d7d30c89e7c85562757bc4724587167ae2df5860efdb62f`,
receipt `87866777a739428ed46b222df9155ddf2f699c9df74e8770fd38e9a9bb1ea01a`
reside in `/tmp/pi-m4-combined-resource-test-20261128-0645/`.
All five inventory hashes in the receipt matched independently; there is no
separate manifest. Both guide hashes were verified unchanged. Reviewer
execution evidence remains read-only source/output inspection, distinct from
caller rerunb61fb3 and hash check665fb8. No reviewer writes, Git, network,
builds, probes, checker execution, installs, delegation or census occurred.

The verbatim returned review is `sketch-review-full.md` in
`/tmp/pi-m4-combined-resource-integration-20261128T0709Z/`, hash
`6b8d586c255d60ff5797cd472c29b9c3cd792b43f92a8662354e68da1213d8a8`.
The production integration contains only the owning mathematical extension,
this review record and the research log, against baseline0049319. Separate
exact-diff review and affected documentation/whitespace/preservation checks
gate publication. The concurrently developing analytic Lean scratch is not
adopted by this documentation change.

Production review by the same separate critic ran07:13:37–07:14:57 UTC,
before its07:18/07:22 bounds. It reread both full guides and replacement
procedure, the complete217-line diff and relevant postimage context. No
defect, warranted improvement or blocking question was found; the entire
review cycle required no repair. All nine manifest entries and three live
postimages matched. Concurrent scratch correctness was outside this review.

Manifest `d8e62605c034eb19f03e4e6653d22508ecea2b15c9efa4979df49d25a029e51b`;
diff `8c07bcdcdd5c4e4a5580ac9362984686ed56a31538e21a5fd7685a9a63f3d854`.
The full verbatim return is `production-review-full.md` in the integration
packet, hash `c804b71973f924ebea68b4ae409a846d7eb6cd4d04b1db518dad46aee4132539`.
Documentationdcd696, whitespace77a2b3 and preservation53ba4e are caller
evidence; reviewer permissions and execution limits were unchanged. Subsequent
edits only record this completion. Affected checks gate publication; no Lean
or actual selected-time result is added.

## Actual finite-tail asymptotics formalization — 2026-11-28 UTC

Scope: BBP/TailAsymptotics.lean, root export, Test.lean and six owning/status
documents against baselinecb4a184. The prior independently reviewed paper
shadow argument supplies the mathematical contract. This component checks the
actual positive tail representation, integer numerator moments, coefficient
integrality, strict factorial moments and finite signed remainder for all K
and N>0. No full modular-shadow or selected-time visitation result is claimed.

Worker source `a74bd1fb2b5d4817422e50dd7a719b661063e4a3c6f3ba22db14d05ac86bb5b8`,
eight-entry manifest
`bf10a911b177948efa102e53c9f5206038903954d31fac39bc17e67de0b0d9a8`,
resides in `/tmp/pi-m4-shadow-core-20261128T0703Z/`; all entries matched197687.
Parent inspected the whole source and importing probe. Production restricts
26 helper theorems to private, renames the namespace and moves diagnostics
to Test.lean, with style-only line wrapping and `show` to `change` repairs.
Nineteen public theorem types and guarded axiom lists, thirteen explicit
boundary consumers and three definition-body consumers form the new audit.

Root builda2c3f6/f19df3, root-only probeb3d3b7/ed38ea and native diagnostics
passed. Full build30cf15/a6ad01 and38 process testscf1c81 passed. The first
full Test failed on a missing outer namespace in the audit; its local opening
was repaired without a theorem change. The rerun, affected documentation and
whitespace checks, preservation checks and independent exact-diff review are
required before acceptance. No review is inferred from compilation.

Corrected Test73cfba/f5f956 passed silently, with all19 exact axiom guards.
Documentationa7c9b7, whitespace1caecf and protectiondf723d passed. All137
protected and11 unrelated identities matched. The complete production diff
and postimages are being frozen for separate review; all executable evidence
remains caller evidence.

Independent production review by `/root/dyadic_grid_independent_review_0649`
ran07:24:49–07:29:47 UTC. Both complete guides, replacement procedure and
pi-argument-critic were read; the guide/procedure hashes matched the established
values. The reviewer inspected the full716-line module,19 public theorems,
nine definitions,26 private helpers, every type/axiom guard,13 theorem consumers,
three definition consumers and the full1187-line diff. It found no defects,
warranted improvements or blocking questions. No D/I/Q disposition or repair
remains; final shadow arithmetic and V were explicitly outside this scope.

All23 frozen integration entries, eight worker entries and nine live postimages
matched independently. Manifest
`b1afc28ed225242875a17dd1c63dec113f0f39213f94b5b99bca1cb0f74f1775`, diff
`fd3f4666d59f59bde5bd0fdb6dee0748b438464e8f5b36cd84ee61a78c5a6d52`,
source `b6ea361b4a8445dc6fb88f0e871e325606a4f7bafd9b76c5bcf594007c37c066`.
The verbatim return is `review-full.md` in the0718 integration packet, hash
`f1ea9fb8d0219bf34c408c67e7bace48e633250cdb98c0a33c8b042f751746a7`.
The reviewer did not reexecute checks or independently re-audit all137 protected
and11 unrelated files; caller checkpoint076124 reverified them. No writes,
Git/network, builds/probes/checkers, installs, delegation or census occurred.
The whole review cycle is complete. Only factual completion edits and final
affected checks follow; proof source, root export and audits stay unchanged.

## Full dyadic comparison and pre-block residue extension — 2026-11-28 UTC

Scope: two new BBP modules, root export, exact Test audits and six owning/status
documents against baselineae02a7a. Full shadow/nonvacuity and actual finite
transfer follow the already reviewed paper argument; the separate residue
extension has its own completed sketch review. No selected-time hit is proved.

The v3/v3a/v4 immutable worker inventories and parent inspections are recorded
in the research log. Early root builds/probes, native diagnostics, full build
3e461b/b3ce86, Test61d31f/1dfd96 and38 process tests4cc33d passed. The only
production proof-source repair was wrapping three long lines. Eight public
types and axiom guards retain every numerical and hit premise; nine explicit
theorem consumers and one definition check include nonempty blocks, a common
anchor, and the conditional endpoint interval(0,1).

Separate paper reviewer `/root/preblock_independent_review_0726` read both full
guides, replacement procedure and pi-argument-critic, and inspected the entire
pre-block report/checker/output/receipt and actual source contracts. Actual
inspection07:26:07–07:29:23 found no defects or improvement recommendations.
Its early07:29 progress label was an estimate and was corrected; it is not
used as clock evidence. All reported packet/guide hashes matched independently.
No writes, Git, network, builds, probes, checkers, installs, delegation or
actual-state census occurred. Checker06f777 and inventoryd28567 are caller
execution evidence, and the separate current Lean diff was outside that review.

The full verbatim return is `preblock-review-full.md` in the0733 integration
packet, hash `c9c2542fa6954fe0a21f67837d17702cb2bad6085dfaca43c5e71aa5ff5d67a9`.
Disposition of its sole Q1: **unresolved, retained mathematical obligation**.
Coverage of r_h does not imply corrected-phase hits because
beta_h=(floor(16^J*S_N)+r_h) mod16^t retains the actual integer branch.
Universal late interior corrected-phase hits would supply the missing premise;
none is proved. This blocks V/M4 acceptance, not the stated residue theorem.

Independent review of the complete production diff is complete as recorded
below. Final affected checks gate publication. The prior sketch review and
compiler results did not substitute for that gate. The supplemental p-adic/Mahler
source search is contextual; no new source theorem or originality claim is used.

The complete905-line production diff, hash
`feaa1954668048beb6ff449254de662aced6d441eca3d28a37feb5da86aeaa0f`,
was reviewed by `/root/dyadic_grid_independent_review_0649` during the actual
07:45:20–07:47:43 UTC interval, before its07:55 endpoint. Both complete guides,
the replacement procedure, AGENTS and argument-critic were reread at the
unchanged hashes. All30 frozen integration entries,20 v3/v3a/v4 entries and
ten owned postimages matched. Full verbatim return: `review-full.md` in the0733
packet, SHA256 `89691379f9d11c7840ae9711d6f1baef3d87e0aacf624d002bbb4143cab8bcb0`.

No defects or nonblocking improvements were found. No new open question was
introduced. Inherited Q1 retains the disposition above: unresolved, blocking
V/M4 but not acceptance of these stated intermediate results. The reviewer
checked all eight public proofs, three private helpers, the numerical error,
complete contracts/audits and every boundary consumer. It verified the single
common witness, original floor/division/real-power bounds, signed error,
interior margin and original recurrence index; `hvisit` remains unproved.
The paper residue integration preserves the actual floor branch.

Review used only file inspection, comparison and hashing, with no writes,
Git, network, builds, probes, checker execution, installation or delegation.
Execution receipts and preservation of protected/unrelated files remain caller
evidence. Caller recheck088d65 matched all138 protected and11 unrelated files.
Only factual completion records changed after the frozen review; Lean proof
sources and mathematical contracts are unchanged. The scoped review cycle is
complete; selected-time hits and V/M4 remain open.

## Rational tail quadrature and exact clearing — 2026-11-28 UTC

Scope: the actual-tail Gaussian construction, exact positive error, fixed-order
odd-denominator obstruction and its limits, integrated into three documents
against baseline db3baef. No Lean changes, sampled actual states or target-hit
claim. Source report:
`/tmp/pi-m4-tail-rational-clearing-20261128-0736/report-v1.md`, SHA256
`e44140f50e4160ca2bbcad1d9dbf0693f7cb1dfa9540584ed2dfeb3eee2a673a`;
checker `14c41dd52dcda140a798ccceef6b1d6683ae1f6f099c65caedfab86a29fe5664`;
receipt `d2d04c45bd5aa91b1a4d970e230d2f2bbb4198b6dbd4d04cd47b0bb088f1d364`.

Separate reviewer `/root/dyadic_grid_independent_review_0649` inspected the
complete report, checker, receipt, source theorem pages 65–66 and related owner
context during the actual 07:54:19–07:57:53 UTC interval. Both full adversarial
guides, replacement procedure and critic skill were read at unchanged hashes.
It verified all reported source/artifact hashes and distinguished caller
checker rerun 37881c from its own read-only inspection. No Git, network, writes,
builds, probes, checkers, installation or delegation occurred.

Full return: `paper-review-full.md` in the 0800 integration packet, hash
`fc8f674237e2a2dcc66be0952fe048ce65ae6ed75a7087c36486ebdefb287126`.
No defects or acceptance-blocking questions. **I1: implemented and verified by
production review.** Monicity and orthogonality imply
`kappa_m<=mu_(2m)<(2m)!`; the positive-node bounds in the exact differentiated
error yield `0<E(N)-R_m(N)<(2m+1)!/N^(2m+2)` for every finite m>=1,N>0.
The owner now includes that proof, separating available uniform analytic
control from unproved growing-order evaluated cancellation.

The fixed-order obstruction retains the evaluated gcd, stabilized 2-adic
valuation, Laurent-polynomial necessity and non-dyadic-coefficient caveat.
It makes no denominator claim for the corrected prefix, no modular-distance
estimate and no exclusion of growing order. Independent production review is
complete as recorded below; paper review alone did not accept integration.

The same independent reviewer examined the entire 202-line production diff
during 08:04:25–08:05:39 UTC, before its 08:11 endpoint. Exact diff hash:
`1a1b628d07006f59c6f28e16731621bc434a84b321f9f96a8e7ed652934a7b2d`;
ten-entry manifest:
`d53272e7badb246aedf5ed9d9c591ff2ba3141c1c7b98f31b964b4cdd3259a48`.
All entries and all three live postimages matched, as did the original paper,
checker, receipt and source pages. Full return `review-full.md` in the 0800
packet has hash `f8cc4f5a0c29ad08fb6d4bbcafb3f3f5f4c74fb3bfb9f302d692ef8d8ba140ab`.

No defects or new improvements/questions. **I1: implemented and verified.**
All fixed-order and modular limits remain explicit. Both full guides and
replacement/critic instructions were reread; truncated output was reread in
smaller calls, leaving no coverage gap. The reviewer used only read-only file
inspection and hashing. Documentation 9516a7, whitespace 29aa3c/7dc3c1,
checker 37881c and preservation 60a950 remain caller execution evidence.
Caller 9ef506 reverified all frozen entries, owned postimages, 145 protected
and 11 unrelated files. Only factual completion records changed afterward.
The required scoped review cycle is complete; V/M4 remains open.

## Second anchor family and compatibility prior work — 2026-11-28 UTC

Scope: three documents against baseline 657bd34, adding the reviewed
five-times-dyadic first-block/grid family and the bounded originality search.
No Lean implementation, all-h extension, target hit or priority claim.

Paper critic `/root/dyadic_grid_independent_review_0649` inspected the full
99-line report, symbolic checker, receipt and actual tail/grid interfaces in
the 0803 packet during 08:11:17–08:12:36 UTC. It found no defects, improvements
or acceptance-blocking questions. The unresolved actual-hit premise remains
explicit. Both complete adversarial guides, replacement procedure and critic
instructions were read at unchanged hashes. No writes, Git, network, builds,
probes, checker execution, installation, delegation or census occurred.

The critic verified the polynomial divisibility, exact sign and error,
conditional recurrence index N+j+1 and the common-anchor selection. It
distinguished the local integer-multiple density theorem from the paper's
natural late-time argument. Report, checker and receipt hashes matched the
log's inventory. Checker bb37b9 is caller execution evidence. Full return
`five-anchor-review-full.md` in the 0818 integration packet has hash
`0bc03a4484ee0b2fc8b2bc23be796e478407d758674e747cb2bce425981ab987`.

The separate originality search supplied source comparisons, not an independent
proof review or priority certification. Its complete report and primary pages,
fixed public Lean revisions and explicit search limits accompany the current
integration. The original BBP expansion is credited as prior work; no inspected
source supplies the precise common-anchor conjunction. Source inspection is
distinguished from rebuilding and axiom auditing external Lean projects.

Independent exact-diff review is complete as recorded below; final affected
checks gate publication. The filtered-tail review is separate and its
mathematical findings are not adopted here.

Production reviewer `/root/anchor_source_integration_review_0822` inspected the
entire 228-line frozen diff during 08:21:56–08:24:09 UTC, before both review
bounds. It found no defects or acceptance-blocking questions and one
nonblocking navigation improvement. **I1: implemented.** Parent moved the
existing `normal-prime-power-columns-do-not-supply-a-sum-estimate` anchor back
immediately before its intended heading; no mathematical text changed.

Exact diff `ffe5e0ef31f137c9d2435ea04d384e90af1d4fd976e8122d48125080f56be8fc`,
manifest `f3f67f6417f49a700e999f53e15203122c7dd0b819e239bf2e5bbf4eb7d5a833`
and external inventory `20bd34fa2df524acfce93bffc17b7fdcea145f701080688f71e4657338f30e1b`
matched, covering all 13 integration and 15 external source entries. Full
verbatim capture `review-full.md` in the 0818 packet has hash
`e00d9b861a9ec4d2943563bc9e12231d0a0040d3e3d0874da5580fef76b06762`.

Both complete guides, replacement procedure, critic context and relevant
interfaces were read. The reviewer checked the source distinctions against
primary pages and public code, without rerunning the search or rebuilding
external Lean. All checker, documentation, staging, preservation and publication
execution remains caller evidence. No writes, Git, network, builds, probes,
checker execution, installations, delegation or actual-state census occurred.
Caller 67e01b reverified all frozen/source entries and protected/unrelated
files before the navigation repair. Final affected checks verify that repair
and factual completion records; no substantive mathematical repair was needed.

## Fractional-shift filter and actual alternative tail — 2026-11-28 UTC

Scope: transform owner and two evidence documents against e8cb577. The known
Ferguson representation, loss of positive moment measure, absolute Cauchy
remainder, dyadic clearing and conditional actual recurrence consumer are paper
results. No new pi series, target placement, Lean proof or V/M4 acceptance.

Reviewer `/root/dyadic_grid_independent_review_0649` inspected the complete
194-line report, checker, receipt, relevant interfaces and source passages
during 08:15:33–08:22:27 UTC, before the 08:27 endpoint. Both full guides,
replacement procedure and critic context were read at unchanged hashes.
It required local primary evidence for the Lerch identity and Bailey formula;
the caller supplied preserved HTML/text/PDF and page render before completion.
No unsupported source attribution was accepted in place of those captures.

**D1: resolved and verified.** V1 omitted `0<=a<b<=1` in the no-wrap consumer.
V2 adds exactly that premise, with no other report changes. V1 remains intact.
The original recurrence index N+j+1 and both error margins are retained.
**I1: implemented and verified in production review.** The signed density is explicitly
zero for `0<=u<11/8`. **Q1: unresolved, retained mathematical obligation.**
The actual auxiliary prefix T_N has no proved selected-time interior hits.
Neither kernel positivity nor original-prefix complete grids discharge Q1.

The reviewer verified the corrected factor-16 normalization, exact known
catalog vector, signed density, absolute finite remainder including K=0,
odd coefficient numerators, rounded radix exponent, factor at most 8 and
constant 196608. It accepted v2 as a paper argument after focused D1 checking.
The finite reconstruction and reciprocal continuation retain the old phase;
no enlarged visitation claim is made.

Full return `paper-review-full.md` in the 0827 integration packet has hash
`ca02c879153339b11b7d30d5c6913c6c51544dd509cadd234363befee7a8a414`.
V2 report `f2a96a71cd585553d06accd4cc88bb69b763c4f1fcfa7cf2676885fdc9932cf0`,
checker `2941ef7f59842b2565a03c293cdbafe02d0f4374f9c96cbf7d6ef80cb20b9203`
and all source/receipt hashes matched independently. Caller checker 54f755
is execution evidence; it establishes symbolic identities, not the analytic
proofs. Review involved only reading, hashing, comparison and preserved images;
no writes, Git, network, builds, probes, checker execution, installation,
delegation or actual-state census occurred.

Exact production review ran 08:36:40–08:38:16 UTC, completing before its
08:40 midpoint and 08:43 endpoint. The reviewer accepted the entire 275-line
diff, manifest `668fe17cc036dfaab9b55209a75abb7aff1b22463921bdad8d5327f2d1c10220`,
and all 11 entries plus nine source entries. All three owned postimages,
145 protected and 11 unrelated hashes matched. Direct hunk reconstruction
resolved a harmless diff-algorithm blank-line alignment discrepancy without
file edits. D1's exact domain/index/margins and I1's zero support were verified;
Q1 remains unproved. No new defects, improvements or questions were raised.

Full production return `review-full.md` has hash
`d7a76d5e72e0af4d4c4563001fbdd74bcfcd646e486f76521078c7e4ea95bd9f`.
Both full guides and the procedure were reread. Reading, hashing and in-memory
comparison were the only review operations. Caller 4f8603 reverified every
frozen/source/protection entry at 08:39:35 before these factual completion
updates. Git baseline/index/remote and executed checks remain caller evidence.
Final affected checks gate publication; this review accepts the documentation
of a conditional paper result, not Lean mathematics, target hits or V/M4.

## Actual cocycle representation tests — 2026-11-28 UTC

Scope: the two-adic reflection owner, research log and this record, against
0bd22d7. The paper result tests exact source applicability and excludes rational
observations of constant finite matrix powers; it preserves the autonomous
rational skew map and all actual target-hit obligations. No Lean/V acceptance.

Reviewer `/root/anchor_source_integration_review_0822` inspected the complete
082418 report, supplement, certificate, self-criticism, source pages and local
interfaces during 08:37:50–08:41:09 UTC, before its 08:44/08:49 bounds.
Both complete adversarial guides, critic skill and replacement procedure applied.
All eight manifest entries and the separate vector-domain supplement matched.
Full return in the 0843 integration packet has hash
`12af5056c6997c6dbfb2e51e0671b0912a2342bc0b310ebfcdd9fd6cf6d4c20c`.

**Defects: none. I1: implemented and verified.** The interpolation
test now explicitly requires f to be definable in a polynomially bounded
o-minimal structure. A mere growth bound on f would not imply the power-germ
property of alpha*t-f(t). The surrounding paper context already gave the
intended hypothesis; the reviewer treated this as nonblocking clarification.
**Questions: no acceptance-blocking question for the scoped results.** A further
centralizer classification is still unproved; other embeddings, observations,
sampling estimates, limiting support and actual target placement remain open.

The reviewer checked all real-vector quantifiers in BSX, the contracting-vector
and reparametrization argument, the exponential-clock obstruction and the
continuous/discrete sampling counterexample. For the matrix claim it checked
Jordan reduction, torsion removal, eventual exponential-polynomial injectivity,
successive rational Laurent constant coefficients and the isolated weighted
pole. F's identical obstruction is retained as a limitation. Schneider's
difference-field results are context only, not imported hypotheses.

PDF extraction was unavailable locally. Parent supplied preserved page renders;
reviewer verified printed BSX pp.3–5 and Schneider pp.3–4 before completion.
Review used only reading and hashing, without writes, Git, network, builds,
probes, checker execution, installations, delegation or actual-state census.
Certificate rerun 1256ab and rendering 8c3d21/a67314 remain caller evidence.
Exact production review ran 08:46:01–08:46:49 UTC, before its 08:50/08:54
bounds. All 233 diff lines, 11 manifest entries and 15 source entries matched,
as did three owned postimages, 145 protected and 11 unrelated files. Every
diff hunk reconstructed its exact postimage. Prior I1 is verified; no new
defects, improvements or acceptance-blocking questions arose. Broader
observation classes and actual target placement remain unresolved.

Full production return `review-full.md` in the 0843 packet has hash
`7da76ac299cb85222ad84a4959c6b802122773a81418a4b262da4848964f7ee4`.
Both full guides and procedure were reused from the preceding complete read
with unchanged hashes verified. The same read-only limits applied; Git state
and executed checks remain caller evidence. Parent 6bcb93 reverified all
frozen/source/protection entries before factual completion updates. Final
affected checks gate publication. No new mathematical repair was required.

## Restricted affine rational centralizer — 2026-11-28 UTC

Scope: three-document integration against 94f4e8b, with the exact affine-fiber
centralizer for both A and F. It is a paper result with no independent action,
actual-phase distinction, general birational classification or Lean/V claim.

Reviewer `/root/dyadic_grid_independent_review_0649` read the full 199-line
report, 69-line checker, self-criticism, manifests, receipts, both full guides,
critic skill and replacement procedure during 08:48:50–08:51:24 UTC.
All eight manifest entries, source PDFs and five page renders matched.
Full return in the 0853 packet has hash
`7443165fa483ee5a24b6c5a67da16bf354e3faef8314874a47d755d13bceabf8`.

**Defects: none. Improvements: no new item.** Author I1's permission to permute
fibers while restricting the fiber coordinate to affine form is implemented
and verified. **Q1: broader classes remain outside scope; retained. Q2: no
actual-phase consequence; retained.** The same theorem holds for avoiding F,
so suspension of this route is appropriate without changing M4's contract.

The reviewer checked rational periodicity, both weighted profiles, trivial
support stabilizers, integer/scalar forcing, negative iterates, uniqueness and
open-domain semantics. The primary one-pole Cerveau–Déserti precedent and
Zhao's broader conditional classification are correctly limited. No full
source-proof audit or originality determination is claimed.

Only reading, hashing and preserved images were used. Two failed pdftotext
reads had exit 127; the caller renders supplied all relevant source passages.
No writes, Git, network, builds, probes, checker execution, installation,
delegation or census. Author ef01b6 and parent replay 37ff25 remain caller
execution evidence. Exact production review and final affected checks gate
publication; no Lean implementation is included.

Exact production review ran 08:56:21–08:57:43 UTC, before its 09:00/09:03
bounds. All 157 diff lines, 11 packet entries, 14 source entries and live
postimages matched. All 145 protected and 11 unrelated hashes matched as well.
No defects; author I1 remains verified. **I2: implemented.** Parent replaced
the preceding stale research-question sentence with a link to the completed
restricted test, retaining the absence of a second orbit-closure action.
This is status/navigation only; affected checks verify the resulting text.
**Q1/Q2: retained**, with no stronger centralizer or actual-phase conclusion.

Full return `review-full.md` in the 0853 packet has hash
`dde4a34343a4e320790b99d1df2e16ba6a5db0da5660608cc6ed93b560c938e2`.
The complete guides and procedure were reused after unchanged-hash verification.
Read-only limits were preserved; all Git/index/remote and check execution is
caller evidence. Caller 047635 reverified all frozen/source/protection entries
before I2 and factual completion updates. Final affected checks gate publication.

## Growing-prime projection comparison — 2026-11-28 UTC

Scope: arithmetic-window owner and two evidence records against 11a9f8b.
The paper result gives changing projected arrays for actual A and the positive
avoiding F with the same primes, horizons and global multipliers. It supplies
no unscaled target hit, mixed-character estimate, Lean proof or V/M4 acceptance.

Reviewer `/root/anchor_source_integration_review_0822` inspected the entire
324-line report, 126-line checker, receipts, four frozen owner excerpts,
combined-resource argument and primary statement pages during 09:00:40–09:04:16,
before its 09:07/09:13 bounds. Both full guides, procedure and critic skill
were reused after unchanged-hash verification. All 14 packet entries and
four recorded owner hashes matched.

**Defects: none. Improvements: none. Questions blocking the paper claim: none.**
The reviewer checked the fixed coefficient/nonzero-partial hypotheses, every
admissible fixed-per-horizon multiplier, exact endpoint and initial atom,
uniform growing-depth height, complete coset cycles and extra points. It
verified the subgroup theorem's exact size/exponent and the fixed-modulus PNT
prime-existence argument, A/D sign proofs, initialized coboundary and F's
exception count. The countermodel's rational period and absence of an actual
unscaled conclusion remain explicit; broader mixed statistics are not adopted.

Full paper return in the 0902 packet has hash
`6e3d28b7312850e1c16c9d68e3598bcf90402b95e5381cebad2ef7864ed94734`.
Source inspection covers Bourgain–Konyagin printed p.78 and the fixed-progression
PNT slide, not their proof chains. Parent replay dbec69 passed 10,818 synthetic
and universal-identity checks; 94f090 verified the identical receipt and intact
originals. Execution is caller evidence. Review used only reading and hashing,
without writes, Git, network, builds, probes, checker execution, installation,
delegation or actual-state census. No priority determination or exhaustive
Lean search is claimed. Exact production review and affected checks remain due.

Exact production review ran 09:08:51–09:09:54 UTC, before its 09:13/09:17
bounds. All 254 diff lines, 11 packet entries, 16 source-file entries and
four worker-input identities matched. The changed owner's baseline input was
checked against its preserved before-file. All three postimages, 145 protected
and 11 unrelated hashes matched; every hunk reconstructed its postimage.
All D/I/Q categories remained empty. No mathematical repair was requested.

Full production return `review-full.md` in the 0902 packet has hash
`1e0052ce026e0fdc8f839740b501c0cf360a2e7e4d18334a8fc3cb4547e52c82`.
The guides/procedure were reused with unchanged hashes; primary coverage and
read-only limits remain those of the paper review. Git state and all execution
remain caller evidence. Parent 9bb698 reverified all frozen/source/protection
entries before factual completion updates. Final affected checks gate
publication. The concurrent mixed-prime work and actual unscaled hits remain open.

## Joint two-prime projection and complementary correlation — 2026-11-28 UTC

Scope: the CRT owner and two evidence records against 88b9d48. The paper
claim gives a joint projected estimate, exact restoration and a positive F
comparison. It supplies no actual restored cancellation, variation bound,
Lean theorem, unscaled hit or V/M4 acceptance.

Reviewer `/root/dyadic_grid_independent_review_0649` inspected the full
331-line report, checker, receipts, five frozen input excerpts and primary
printed pages38,42,43 during 09:22:36–09:28:26. Both full adversarial guides,
replacement procedure and critic instructions were checked or reused after
unchanged-hash verification. Both the mixed and preceding projection packets
have all14 manifest entries intact; preserving the latter is not accepting it.

**Defects: none in the A/D/F applications. I1: implemented.** All transitions
are expressly restricted to 0<=n+1<H; Q need not clear A(H).
**I2: implemented.** The uniform ordered-partial argument explicitly assumes
offsets1,...,8, as used for A/D. F uses the separate coboundary transfer.
**Q1: retained.** The actual complementary correlation remains uncontrolled.
**Q2: retained.** F's variation theorem supplies no actual A variation bound;
the proposed diagnostic is a question, not an adopted result or promised route.

The reviewer checked both CRT formulas, integer branches and simultaneous
activations; growing-depth unit survival; local orders and fixed total prime
multiplicity; the period-length repair; pointwise versus ambient conductors;
log Q=6H+o(H); F's O(L) exceptional set and mean-one restored correlation;
and its squared variation 2N+o(N), hence total variation at least N+o(N).
The source is used only up to one period before splitting longer sums.
No unrestricted repeated-period reading or full classical proof audit is claimed.

Full return in `/tmp/pi-m4-mixed-prime-integration-20261128T0932Z/` has hash
`28581d4c5bf289cfecf74c36b5bbcd9e2a9fa1c02fca4e16d2cafddfbaf3c2e5`.
Review used only reading, hashing and preserved images: no writes, Git,
network, build, probe, checker execution, installation, delegation or census.
The later explicit parent replay 82e3a4 returned exit0; 20d2f3 verified its
receipt matched and originals remained intact. Those are caller execution
evidence. Its 60,791 assertions include 55,582 repeated elementary division
cases and do not certify the analytic or universal results. Exact production
review and final affected checks remain due; no originality claim is made.

Exact production review ran 09:34:21–09:35:45, before its 09:40/09:44 bounds.
All295 diff lines reconstructed their postimages. All11 frozen entries,
31 source entries, three live postimages, 145 protected and 11 unrelated
hashes matched. No defects; I1/I2 verified and Q1/Q2 retained.
**I3: implemented.** The log now expressly states normalized means tending
to zero and one, matching the unchanged mathematical owner. This summary
clarification and factual completion updates are the only post-review changes.

Full production return `review-full.md` in the 0932 packet has hash
`a2b8c4667ee76bdd04b074a17762feb517d3f1b775dbab3bafe091c2b86a919b`.
Both full guides, procedure, repository instructions and critic context were
reused after unchanged-hash verification. Only reading, hashing and in-memory
comparison occurred; Git provenance and executions remain caller evidence.
461ab4 reverified the full inventory before the final updates. Affected checks
gate publication; the review grants no V/M4 or actual-variation conclusion.

## Variation diagnostic and moving-target source test — 2026-11-28 UTC

Scope: CRT and language owners plus two evidence records against4951e00.
These are paper diagnostics with no actual variation bound, canonical
odd-carry theorem, selected target hit, Lean result or V/M4 acceptance.

Reviewer `/root/dyadic_grid_independent_review_0649` inspected the complete
309-line variation report,102-line checker, inputs, DLMF formulas and retained
contracts during09:40:28–09:42:40. All11 entries and both prior14-entry packets
matched. **Defects: none. I1: implemented.** The owner specifies canonical
r_0, r=r_0+Pk_0, m|M and Q(S'_N-S_N)=P(M/m)(k-k_0), plus reduction of the
inverse modulo m. **Q1/Q2: retained.** Actual Abel regularity and identification
of the initialized entry remain unproved; the variation repair is suspended.

The review checked telescoping, all positions of variation, sufficient versus
necessary budgets, exact forcing and concentration, root-shadow constants,
the full15P|h|16^N approximation denominator, greedy edge accounting, the
Mobius grid with either sign of h, and the slow/fast forced paths. It retains
loss of initialization and later denominator profiles. The F consequence
depends on the separately reviewed projected estimate and exceptional set.
Full return in `/tmp/pi-m4-variation-moving-integration-20261128T0941Z/`
has hash `914ddf99882f35c5eaf1c4df60ca15a3a9bef1438bd64c143465256df26f1da1`.

Reviewer `/root/anchor_source_integration_review_0822` inspected the complete
moving-target report/checker/inputs and Vojta's printed pp.552–554 during
09:35:01–09:39:13. All15 manifest entries matched. **Defects: none.
Improvements: none. Q1/Q2: retained.** A strong admissible approximation
from actual avoidance remains absent; other representations, nonlinear
targets, variable dimensions or growing place sets are outside the test.

The source requires independence on every infinite coherent subset, even
when its maximum uses independent pairs. The forcing-centered family fails
that condition. The constant family satisfies it but gives only O_S(log n)
proximity versus linear height. The review verified carry16, fixed-S norms,
the exact infinity-plus2 bound, fixed-block rank, F comparison and the separate
synthetic even-carry fixture without assigning eventual even carries to F.
Full return in the0941 packet has hash
`2ccacbe8c9bcba85d8af95972c003373b229d41c42ad93fc8c5a6983d43b3850`.

Both reviewers used only reads, hashes, preserved images and clocks, with
complete guides/procedure/critic context read or reused after unchanged-hash
verification. Neither ran checkers, Git, network, builds, probes, installations,
delegation or actual-state census. Parent09747d supplies exit0 replays of501
and786 synthetic/formal assertions with results matching the preserved receipts.
The first parent comparison failure was a wrapped-result schema mismatch,
resolved after inspection; no proof or checker repair occurred. The full
source proof chains and analytic/asymptotic inputs are not certified by these
finite checks. Exact production review and final affected checks remain due.

Exact production review ran09:47:04–09:49:33, before09:52/10:00. All378 diff
lines reconstructed the four postimages. All14 packet entries,60 sources,
144 protected and11 unrelated hashes matched. No defects; variation I1 closed.
**I2: implemented.** The common-Q projection claim now explicitly stays within
the fixed horizon, in particular throughout the homogeneous piece. This
scope clarification and factual status updates are the only post-review changes.
All four Q obligations remain; neither actual regularity nor sufficiently
strong approximation from avoidance has been established.

Full production return in the0941 packet has hash
`492b6410a3300e681279b48338a68000e7f8b34c3877822b9f168610f4f72fb2`.
The reviewer also read the complete moving-target report/checker and inspected
Vojta's preserved source pages. Full-guide/procedure/critic hashes were unchanged.
Read-only limits held; recorded Git and execution facts remain caller evidence.
Caller eda1bf reverified all frozen/source/protection entries before I2 and
completion updates. Final affected checks gate publication; no V/M4 acceptance.

## Euler radial orders and natural boundary — 2026-11-28 UTC

Scope: generating-function owner and two evidence records against ecc01ae.
The paper results reject formal-square/radial and unqualified-continuation
consumers. They give no actual carry-parity, C_odd, V or M4 conclusion.

Reviewer `/root/anchor_source_integration_review_0822` inspected the full
original report, checker, receipts and evidence, then the separate supplement
after receiving immutable hashes, during09:57:29–09:59:45. Both primary theorem
images, the Baker PDF hash, all seven original and all three supplement
entries matched. Full guides, procedure and critic hashes remained unchanged.

**Defects: none. Improvements: none required. Q1/Q2: retained.** Quantitative
control of the same selected-state factor J_y is missing; other specified
normalizations, sector estimates and selected-state objects remain outside
the negative conclusions. The exact Q_k=P_A*J_y identity is retained.

The review checked normal convergence, unique Euler exponents and the parity
equivalence; formal Pomerat–Straub hypotheses; exact partial fractions and
branches; Baker's logarithm independence including1; the dominated radial
limit; both summations by parts and l1 convergence for arbitrary-order squares;
infinite radial order for the nonnegative actual carry product; and the
supplement's resonant/nonresonant bounds, nonzero constant, strict exponent
bound and dense-root obstruction. Mixed-sign exponents and lost initialization
in the synthetic square are explicit, without a leading-constant match.
The natural-boundary mechanism also applies to F and supplies no phase selection.

Full return in `/tmp/pi-m4-euler-integration-20261128T0959Z/` has hash
`8b5e6e5f3838ea5aec817215b2be12080121eaee1f30596ec50a4b722b0002de`.
Only reads, hashes, preserved images and clocks were used: no writes, Git,
network, builds, probes, checkers, installations, delegation or actual-state
census. Parent be6ede/6dbf17 provide the separately copied replay evidence:
1,700 plus1,057 assertions, exit0 and byte-identical receipts. The original
files stayed unchanged, reverified cd95d0. These finite checks do not certify
the analytic limits, Baker or universal visitation. Exact production review
and affected checks remain due; no source-proof-chain or originality claim.

Exact production review ran10:05:58–10:07:19, before10:11/10:17. All279 diff
lines reconstructed the three postimages, with all previous contents intact.
All11 frozen entries,17 sources,145 protected and11 unrelated hashes matched.
No D/I; Q1/Q2 retained. The owner preserves the full selected-path factor,
all source hypotheses and branches, both radial limits, mixed signs and
initialization distinctions, dense-root argument and generic F applicability.

Full return in the0959 packet has hash
`2da7e8de140ca6ab804e53336bac508cca71053236d05b2f8ed683843fc79757`.
Complete guides/procedure/critic context were reused after unchanged-hash
verification. Source images remained those of the accepted paper review.
Read-only limits held; Git relationships and executed checks remain caller
evidence. Caller3dc171 reverified the inventory before factual updates only;
the mathematical owner is unchanged. Final affected checks gate publication.

## Arithmetic sizes and finite-radius obstruction — 2026-11-28 UTC

Scope: the generating-function owner and two evidence records against5e09504.
The test separates local convergence from two global arithmetic premises,
then strengthens the same-carry-series continuation obstruction. No C_odd,
V/M4, originality or Lean acceptance is requested.

Reviewer `/root/dyadic_grid_independent_review_0649` inspected the full
334-line report,89-line checker, evidence and receipt during10:18:48–10:21:57,
before10:27/10:35. All15 manifest entries matched, including at completion.
The reviewer visually inspected BCL pages10,11,13,14,48,49, CL printed196
and PNT slide3; full guides/procedure/critic reads were reused after unchanged
hash checks. The parent also inspected those source pages and report.

**Defects: none. Improvements: none required.** The checker writes its
receipt beside itself; after the reviewer flagged that behavior, the parent
replayed a byte-identical copy in separate scratch space. The reviewer
verified both copied checker and resulting receipt against the unchanged
originals. No replay-handling correction remains.

**Q1 retained:** avoidance has not been shown to force positive-capacity
continuation of the same carry germ. A centered p-adic disk of radius>1
would suffice, but deriving it is substantive missing mathematics.
**Q2 retained:** nontrivial simultaneous uniformizations, noncircular domains,
nonlinear transformed objects and other height-sensitive criteria remain
outside this test. Only the two direct applications are suspended.

The review checked cumulative C_N=D_N indexing; all first-pole residues and
prior integrality; the rational shear and exact m_p-1 size denominator;
PNT weights6 and8; product upper bounds rather than exact decay exponents;
the cumulative-max definitions of rho/sigma/tau; the largest supported F
offsets; and rationality, not merely algebraicity, under identity
uniformizations. Hypothetical evenness supplies no continuation gain, and
F's eventual periodicity distinguishes only rational period.

Full return in `/tmp/pi-m4-adelic-integration-20261128T1022Z/` has hash
`6a19a3108faea8816e1aaa382f2a2c59be0ebce32bffc208f390da963d15a3b7`.
Parent5f0328 supplies the separate796-assertion replay, exit0. The reviewer
used only reads, hashes, preserved images and clocks; no writes, Git,
network, builds, probes, checker execution, installation, delegation or
actual-state census. Finite checks do not certify PNT or analytic limits.
Full external source proof chains were not audited. Exact production review
and affected checks remain required before publication.

Exact production review completed10:32:27–10:34:13, before10:38/10:44.
**D1 resolved:** the original wording "proves no odd carry occurs" could
assert absence of odd carries. The sole owner repair says "gives no odd-carry
conclusion"; the reviewer verified it against the intact original and a
separate repair snapshot. No remaining/new defects or required improvements.
Q1/Q2 remain open. This finding belongs to the integration review, not the
earlier no-defect paper verdict.

All251 diff lines/four hunks reconstructed the three postimages. All11
original entries,18 source files,145 protected and11 unrelated hashes
matched. Original manifest
`ba9e94f338071dbcb0207a54f96e6ed7c2b1058721b38ca8a6284d1d168c5537`;
repair manifest
`0b2f3689c15aec323939290fd955ff24eae5a5ff41efd3b85a4964126862d4d8`.
Full production/focused-repair return in the1022 packet has hash
`8409da79667ab12fc55ec471b6ef03c0711ee35f769ab1d752ee62c36bddbd26`.
Prior complete guides and source-page inspection were reused after hash
verification. Read-only limits held; Git and execution facts remain caller
evidence. Parent c2b129 verified exact repaired owner and all inventories
before factual updates only. Final affected checks gate publication.

## Restricted-elementary counting source — 2026-11-28 UTC

Scope: concise generating-function addendum and two evidence records against
77aae52. Reviewer `/root/dyadic_grid_independent_review_0649` read the full
211-line paper and inspected BN pp.237–238 and vdD–M pp.1370,1380 during
10:39:29–10:42:09, before10:45/10:51. All20 artifacts matched. Both complete
guides/procedure/critic reads were reused after unchanged-hash verification.

No defects. I1 implemented: the recurrence proposal links to its archived
assessment and is not presented as a new mechanism. Q1 applicable counting
or additional same-set low-height witnesses and Q2 actual odd-carry count
remain open. The source-fit, inverse definability, exact reciprocal height
and sample-count comparison check out; these supply no new visitation step.

Full paper return in `/tmp/pi-m4-counting-integration-20261128T1041Z/` has
hash `8f521620afdc12e1bf2eeba304d95e541663fcaae1ff3f7d8a18b747d4bb2357`.
Parent ab0a9e/ea0b3f read and verified the packet and inspected all four
source images. No numerical checker was needed. Read-only reviewer limits
held; download/render statuses are author evidence. Source proof chains,
exhaustive literature and Lean were not audited. Exact production review
and affected documentation checks remain due; no C_odd/V/M4 acceptance.

Exact production review10:44:43–10:45:21 found no defects/new improvements;
I1 closed and Q1/Q2 retained. All112 diff lines/three hunks reconstruct the
postimages;11 packet entries,21 sources,145 protected and11 unrelated hashes
matched. Manifest
`ef9f08411179175ff5f60e075dd6307b0bb2919ecad84093fd6a0f91898555fe`;
full return in the1041 packet
`090df8781a3923484d33a70e68f6528b384ca98c2711477c7b0008884b380740`.
Source-page and full-guide reads were reused after unchanged-hash checks.
Read-only limits held; Git/check claims remain caller evidence. Parent00c5ad
reverified all inventories before factual completion updates. No mathematical
owner change followed review; final affected checks gate publication.

## Even binomial differences and primitive rounding cost — 2026-11-28 UTC

Scope: rational-forcing owner and evidence records against91dcf04.
Reviewer `/root/dyadic_grid_independent_review_0649` read the original262-line
report/114-line checker, ledger and receipt, and inspected Bell–Chen p.2
during10:50:58–10:55:19. All six frozen entries matched. Both complete
guides/procedure/critic reads were reused after unchanged-hash checks.

No defects or required improvements. Q1 actual correlated-error control
and Q2 growing-order nonvanishing/consumer remain open. The review verified
all a/b endpoints and signs, zero sums, mass17B, exact gcd transfer,
primitive parity budget and explicit overlap with the archived norm>=34
lemma. The even exact-A comparator has carries6,4 from n=1 and an irrational
nonzero seed. Neither the box bound nor that comparison determines the
actual initialized error. Fixed-order recurrence use does not apply to d(n).

Full original-paper return in `/tmp/pi-m4-stencil-integration-20261128T1053Z/`
has hash `a2ef4f027d475dd8a2a2c068b83af71d6e217195fe57b801aa439ec527464d00`.
Parent replay3e6e06 passed886 assertions, with4a0864 preservation evidence;
the reviewer read the checker but did not run it. Read-only limits held.
No source proof-chain, Lean, originality or actual-state certification.
The elementary supplement arrived after that verdict and needs a separate
focused review; exact production review and final checks remain due.

The separate elementary supplement passed focused review10:58:29–10:59:05,
with no D/I and all open obligations retained. The reviewer read all76 lines,
verified its manifest and the unchanged original packet, and reconstructed
the Newton formula, d=0 case, degree bound, convergent integer differences
and rational-tail contradiction. No external theorem is needed for this
fixed-order conclusion; no varying-order transfer is supplied.
Full focused return in the1053 packet has hash
`65dae70ed62525dc0128e747d14fd0d96d11bd5def222bf3f1cabdda5f2c277d`.
Read-only limits held; no checker, build, probe or census was run. Parent66ab20
read the full supplement. Exact production review and affected checks remain.

Exact production review11:00:50–11:02:23 passed with no D/I, all open
obligations retained. All187 diff lines reconstructed three postimages;
12 frozen entries,11 sources,145 protected and11 unrelated hashes matched.
Manifest `61518e6e668da73beb83a1f526f37c0b6d23743decdddce3c8254518f0497b12`;
full return in the1053 packet
`ff3a846e53a38c49642d647fa808cf2a1cc1c72428bfd4f36e0c1513e0c1c210`.
Complete guides were reused after hash checks. Read-only restrictions held;
Git and execution claims remain caller evidence. Parent c43315 reverified
all inventories before factual updates only. The mathematical owner is
unchanged; final affected checks gate publication. No discovery claims adopted.

## Inconclusive discovery checkpoint — 2026-11-28 UTC

Scope is two evidence records against7e9bf7f, with no mathematical owner
or Lean change. The compact record preserves the earlier publication,
inconclusive discovery outcomes and changed source question; the unreviewed
Cantor interface is not adopted as a theorem. Exact production review and
affected documentation checks are pending. C_odd/V/M4 remain open.

Reviewer `/root/dyadic_grid_independent_review_0649` completed exact review
11:32:07–11:33:01. No D/I; Q1 selected-floor control, Q2 source applicability
and Q3 C_odd/V/M4 remain open. All56 diff lines reconstructed the postimages;
9 frozen entries,4 sources,147 protected and10 untracked files matched.
Manifest `e5c0296656551d3215cc574b0cb39ab5242771001792720a723311b660197902`;
full return in `/tmp/pi-m4-discovery-checkpoint-20261128T1131Z/` has hash
`bcab9bdf93ff6c192b7de7edf397e6ef5f7005cb3fb53bc4fc290f478d27b200`.
The additional Cantor completion receipt was read separately, hash
`2dcaae1d4e49270fd2dcb6bb384d213dd3cdbed5093a62dbbdaea1e4efb8bf1a`.
Both complete guides/procedure/critic reads were reused after unchanged-hash
checks. Read-only limits held; remote and execution observations remain caller
evidence. Parent83c0e7 reverified all inventories before factual updates.
No old source theorem or mathematical proof was newly audited. Final affected
checks remain due; this is not a new mathematical result or M4 acceptance.

## Fixed-entry height and approximation sources — 2026-11-28 UTC

Reviewer `/root/dyadic_grid_independent_review_0649` separately reviewed the
two compact paper packets. Source review11:54:38–11:56:09 found no D;
I1, replacing ambiguous "initialized period" by "initialized history", is
implemented in the owner while preserving the frozen original. Q1 actual
restricted-digit exclusion, Q2 exact-radix control and Q3 C_odd/V/M4 remain.
All40 source entries matched. The reviewer read89 report lines, all ten page
extracts and the retained inputs, and visually inspected the four central
pages (Fischler–Rivoal pp.800,802; Fischler pp.202,205).

Height review12:03:28–12:04:51 found no D/I. Q1 actual setwise Diophantine
separation, Q2 positive slope/every-horizon control and Q3 C_odd/V/M4 remain.
The reviewer reconstructed the strict tail margin, canonical carry induction,
reduced approximation subsequence, rational-affine exponent invariance and
ceiling using the actual mu(pi). The anchor and hole stay fixed, but rational
entries vary; no infinite avoiding rational trajectory follows.
Report6d314ad632630bedaa51ef5d57a2769126bd083d53c5d0a90f8661f573fc3ceb
and completion2c94193f03268fa640df410b8f81f0da73cecd6e8616659f379a5b239f8a9a26
matched. BMPS is contextual, unused and only caller-inspected.

Full returns in `/tmp/pi-m4-fixed-entry-integration-20261128T1204Z/`:
source fd49c893380b3772683d56cb4c2cad6e8ef8f2882a9263d13524910d22483e28;
height c43001fb41744b53f356c2e040b4fc8eda529b8ce8d7f0f3c628d4276ae9b9a2.
Both complete guides/procedure/critic reads were reused after unchanged-hash
checks. Read-only restrictions held; no numerical checker was needed.
Source proof chains, originality and Lean are unaudited. These are scoped
paper reviews; exact production review and affected checks remain required.

Exact three-document review12:09:09–12:10:05 completed with no defects or
additional improvements. Source I1 is closed; both source Q1/Q2, height
Q1/Q2 and common Q3 remain as stated above. The reviewer read the full138-line
diff, both full returns and surrounding context, reconstructing every hunk.
All12 manifest entries,44 sources,146 protected files,10 untracked files
and three live postimages matched. Manifest
e7f621a90c765f5a95c8ed8146bbb327a666f792508bdb72a6d75551e50a3cfe;
full return `production-review-full.md` in the1204 packet:
063b5b2494345d21758d1c329cd7d39b2158e2f83ce92c6bde27518d4b9d0c60.
Parent a43610 independently reverified those inventories, baseline and empty
index before these factual completion updates. Read-only limits held;
execution and remote observations remain caller evidence. Final affected
checks remain due. This is neither a new Lean result nor M4 acceptance.

## Additive and projected discovery records — 2026-11-28 UTC

This two-document scope records the published dd161b2 checkpoint and two
inconclusive discovery returns. The Iyer consumer and periodic projection
tests are not adopted mathematical results; their full returns are frozen
in `/tmp/pi-m4-discovery-checkpoint-20261128T1240Z/`. No source proof-chain
audit, original result, new Lean proof or V/M4 acceptance is requested.
The review concerns accurate attribution, preserved limitations, actual
publication evidence and exact task-owned scope. It must retain the
missing single-time selection and actual integer-history obligations.
Preparation began12:39:29 with12:47/12:58 checkpoints; exact review and
affected validation remain required.

Reviewer `/root/dyadic_grid_independent_review_0649` completed12:40:32–12:41:03
with no D/I; Q1 single-time selection, Q2 actual joint branch/history and
Q3 C_odd/V/M4 remain. It read all57 diff lines, both returns and the supplied
publication receipt. All10 manifest entries, the separate source receipt,
147 protected files,10 untracked files and both live postimages matched.
Manifest0be73c4395fafec6bede808a6d441000b865939449573db4aef5ef8918d3ef43;
full return `production-review-full.md` in the1240 packet:
f51b6d0e15482a1bb78a2154a320528137e7f021225163f9d5d278f7ac762e7d.
Parent714fed independently reverified integrity before factual updates.
Both full guides/procedure/critic reads were reused after unchanged-hash
checks. Read-only limits held. This is a record review; the calculations
and source proofs remain unadopted, and execution/remote observations are
caller evidence. Final affected checks remain due.

## Resonant-column entropy — 2026-11-28 UTC

Scope: the90-line report `/tmp/pi-m4-resonant-entropy-20261128T1300Z-report-v1.md`,
hash f2737f478e7b86c53daaeaf55418c591a4f42daa633cc964d3f9ba8be7f77371,
with five-entry inventory8789a96a40c38a0af6188d6d3367e641f797a487da018604a1a960c00f74e65a
in the1301 review packet. Separate reviewer
`/root/dyadic_grid_independent_review_0649` completed13:00:33–13:02:38.
Full return in `/tmp/pi-m4-entropy-integration-20261128T1302Z/paper-review-full.md`:
315868ffbd0ae104fa7c649980fe1bb089e48b6b6389204806f551fa1e62e658.

D: none. I1: implemented only in production, retaining the frozen report;
zero-boundary uniqueness is under coefficient matching. Q1 sparse cutoffs,
Q2 controlled infinite sums, Q3 individual V_l entropy/activity and auxiliary
index scope, Q4 C_odd/V/M4 are retained. The reviewer reconstructed the
cutoff limsup, exact2m-term telescoping and irrational alternating boundary,
and inspected the cited entropy definitions/proofs and existing column inputs.
Both full adversarial guides, procedure and critic instructions were reused
after unchanged-hash checks. No full transitive source audit is claimed.
Read-only limits held: no Git/network, writes, builds, probes, census,
checker execution, installation or delegation. Parent834af8/0ca78a read and
verified the report, full return, source inventory and original owner archive.
This is paper review; exact production review of the three owned documents
against6c77cce and affected checks remain due. No Lean or π visitation claim.

Exact production review13:10:17–13:11:32 passed with no defects or new
improvements. I1 is closed; Q1–Q4 remain. All151 diff lines reconstructed
the three postimages;10 manifest entries,6 sources,146 protected and10
untracked hashes matched. Manifest
38bc49177681f9c3b59ae99ef2a49fa36d9d52958b011cb7c55bf874774f5ae2;
full return in the1302 packet
8fe6b4e575c67755ebf7a2b61dced634a36ed12920ff58b045c98c0f6ddc2f53.
Original owner archival matches both the historical inventory and beforeimage.
Both complete guides/procedure/critic were reused after unchanged-hash checks;
read-only restrictions held. Parent893c20 reverified the inventories and
owners before factual updates. Check executions and remote state remain
caller evidence. Final affected checks and publication remain due.

## Separated-cutoff entropy — 2026-11-28 UTC

Paper scope: the 178-line report
`/tmp/pi-m4-separated-cutoff-entropy-20261128T1318Z-report-v1.md`, hash
f957ae04f2b689fedea877e6b897716f12b130f65bf25870d3619d566b676cde.
Reviewer `/root/dyadic_grid_independent_review_0649` completed
13:19:10–13:22:42, with no D/I. Prior Q1 is closed: no unbounded subsequence
of these complete cutoffs has upper remainder entropy tending to zero.
Q2 other core families, Q3 close interval sums and individual pair estimates,
Q4 pi entropy/normality, early hits and C_odd/V/M4 remain open.

The reviewer reconstructed degree eight, unique-prime nonvanishing, the uniform
17^(K+1) error, exact reduced conductors, |S|+1 pieces, full-prefix discrepancy,
static transfer and the ordered liminf deduction. All four source entries
matched inventory 4b960535711102d97baba1e4a5dc8801e6d718b43f17e3755de3d1e602d80891.
Full return in `/tmp/pi-m4-separated-cutoff-integration-20261128T1322Z/paper-review-full.md`
has hash 99f929eb0f5b9411c77066d6c63de082886b5c3e39f5401abc31055a8ffc0988.
Both complete guides, procedure and critic instructions were reused after
unchanged-hash checks. External discrepancy/transfer, entropy and PNT inputs
remain retained; no complete proof-chain audit was added. Zhang/Anderson are
contextual, not imported conclusions. Read-only limits held: no writes, Git,
network, builds, probes, checker, census, installation or delegation.
Parent fc61b5/ef95b3 read and verified the report and full return. Exact
three-document production review against 51de45a and affected checks remain.

Exact production review 13:25:32–13:26:57 passed with no D/I. Prior Q1 is
closed within scope; Q2–Q4 remain. All 176 diff lines reconstructed the three
postimages; 10 manifest entries, 6 sources, 146 protected and 10 untracked
files matched. Manifest
e9080bf725d84e32c373400169aca77f58e614514ba5ff4e5f3c3be1e7928aea;
full return in the 1322 packet
9e60d22cbab348dfc91d71d0016d286342328010d7c3fbfa29c3c5b3e2892239.
Both complete guides, procedure and critic instructions were reused after
unchanged-hash checks; read-only limits held. Parent 2464f2 reverified all
inventories and owners before factual updates. Executed checks and remote
state remain caller evidence. Final affected checks and publication remain.

## Time-selection discovery record — 2026-11-28 UTC

Scope: two evidence records against ddbb0b4, with no mathematical owner or
Lean change. The monodromy and prescribed-pole screens supplied no new
finite-hit consumer; their calculations remain unadopted. Sources and full
returns are retained in `/tmp/pi-m4-discovery-checkpoint-20261128T1340Z/` and
the linked 70-line report. This record preserves publication, the corrected
denominator concern, and the next bounded discovery question. It asserts no
new impossibility theorem. Exact record review and affected checks remain;
C_odd, V and M4 stay open.

Exact record review 13:42:09–13:42:39 passed with no D/I; Q1–Q3 remain.
All 53 diff lines reconstructed both postimages; 8 manifest entries,
5 sources, 147 protected and 10 untracked files matched. Manifest
4968a845711f6eced90670d72f2e4323479db8798f99e774b40f3ce3fb914160;
full return in the 1340 packet
b0998cdf91fdebef8fa34794146130f45ea51af74cd254737c63ff159eb5d709.
Both complete guides, procedure and critic instructions were reused after
unchanged-hash checks. Read-only limits held; worker execution and caller
checks remain supplied evidence. Parent 6ee894 reverified integrity before
factual updates. The screen calculations remain unadopted; final checks remain.

## Actual-weight packet entropy — 2026-11-28 UTC

Paper scope: `/tmp/pi-m4-resonant-packet-20261128-fresh-time-selection.md`,
130 lines, hash c08f8ee14f3ca51762ba0a913faf2a042f4703fc92f6c4b134143b306e27b80e.
Reviewer `/root/dyadic_grid_independent_review_0649` completed
13:56:56–13:59:41. D: none within the finite-packet/residue-4 scope.
I1 circle convergence and I2 eligible residue-4 packets with the explicit
all-but-finitely-many width condition are implemented; the original remains
frozen. Q1 residual/decomposition, Q2 infinite sums/common grid and Q3 actual
hits, C_odd/V/M4 and density of individual packet orbits remain open.

The reviewer reconstructed the reciprocal identity, integrality, all-prefix
activity fraction, fixed-point atom/entropy bound and partition limit. All
four sources matched inventory
36fa5355f21b4cee60538476faa64323b1f36b3225724d5d14c04749d4cc939b.
Full return in `/tmp/pi-m4-resonant-packet-integration-20261128T1403Z/paper-review-full.md`:
b12729276cbb44c00b5510e0788b4604eea3c16a7776dd23268abbb3228cadaf.
Both complete guides, procedure and critic instructions were reused after
unchanged-hash checks. Read-only limits held; the worker's symbolic-check
execution remains reported evidence, and full external entropy proof chains
were not audited. Parent 4ce9aa/4ae497 read and verified the report and review.
Exact three-document production review against ab4f96b and affected checks
remain due. No Lean, originality or actual time-selection result is claimed.


Exact production review 14:06:40–14:08:04 passed with no D or additional I.
I1/I2 are resolved; the original Q3 normality wording was too broad because
Hup below one excludes normality. The corrected density question and Q1–Q3
remain. All 150 diff lines reconstructed the three postimages; 10 manifest
entries, six sources, 146 protected and 10 untracked files matched. Manifest
1d50786c62b7df99ed55138c433a7bec028f2db06c32144a1644692dbfbc0681;
full return in the 1403 packet
b690739f94773e1de631c7fd4c57cc4ab661b1355ad3e88d245f293fa3538c0d.
Both complete guides, procedure and critic instructions were reused after
unchanged-hash checks. Read-only limits held. External entropy proof chains
were not newly audited; check executions and later remote observations remain
caller evidence. Parent 4ed43e reverified integrity before factual updates.
Final affected checks and publication remain due; C_odd/V/M4 stay open.


## Infinite fixed-support cores — 2026-11-28 UTC

Paper scope: the 157-line report
`/tmp/pi-m4-infinite-smooth-core-20261128T1408Z-report-v1.md`, hash
5eb4ed7377d8151116929ea7260f00486285df74a8fea667c78b8362a30eb5ec.
Reviewer `/root/dyadic_grid_independent_review_0649` completed
14:12:02–14:14:38. D/I: none. Q1 residual/time-selection estimate,
Q2 growing support and Q3 V/M4 remain open. This is a paper specialization
of retained external source results, not a project Lean or originality claim.

The reviewer checked regrouping, unscaled tail, raw 2-part clearing, exact
top-level 17 denominator, all insertion levels, fixed polynomial cap and every
certificate quantifier. All six source entries matched inventory
46a861a211bf5c69bc9c67e03de52c4d0cb934e7e2295fe33ba897aaff10da23.
The TeX statements/proofs, all 112 certificate-source lines and all 232
smooth-orbit-source lines were read. PDF extraction was unavailable; the PDF
was hashed and primary TeX inspected, without a new visual render. No external
build, transitive axiom audit or complete dependency audit was performed.
The inspected and reported replay revisions remain distinct.

Full return in `/tmp/pi-m4-infinite-smooth-core-integration-20261128T1416Z/paper-review-full.md`:
51590925bf3dd04e93a29e7427d4828ca41a41403852f712667543fdaa887cb4.
Both complete guides, replacement procedure and critic instructions were reused
after unchanged-hash checks. Read-only restrictions held: no writes, Git,
network, builds, probes, checker, census, installation or delegation.
Parent 955082 reverified the sources. Exact production review against 040f49e
and affected checks remain due.


Exact production review 14:17:08–14:17:58 passed with no D/I; Q1–Q3 remain.
All 169 diff lines reconstructed the three postimages; 10 manifest entries,
eight sources, 146 protected and 10 untracked hashes matched. Manifest
5bc946254c783eeff1c8142334e8d3acef874463445462acf961758d5bf003bc;
full return in the 1416 packet
dcaa1e6edee1df682fcdbe59aa6dd079441461773b43df9821f324af4aa0ef02.
Both complete guides, procedure and critic instructions were reused after
unchanged-hash checks. Read-only limits held; source and replay evidence limits
remain explicit. Executed checks and remote verification remain caller evidence.
The parent reverified all inventories and live owners before factual updates.
Final affected checks and publication remain due; no M4 acceptance is claimed.


## Actual packet disjunctivity — 2026-11-28 UTC

Paper scope: the 188-line report
`/tmp/pi-m4-resonant-packet-disjunctivity-20261128-v1.md`, hash
b6621bdcf968beabfb73d1f1f6928770d1eeaadf890d0802b36a9507e8937e64.
Reviewer `/root/dyadic_grid_independent_review_0649` completed
14:25:06–14:27:43. D/I: none. Prior packet-density question is closed
at paper level. Q1 complementary phase/decomposition, Q2 infinite sums,
common grids and the restricted partition obstruction, and Q3 C_odd/V/M4
remain. Explicit scaled windows are not transferred to unscaled X_M.

The reviewer checked all 188 report lines, all 322 affine-source lines,
relevant principal-order/LTE bodies and exact Test types/guards/consumers.
Lower-depth integrality, the uniform tail constant, translated grid, strict
endpoint margins, finite-kernel unscaling and X_M tending to zero were checked.
All six source entries matched inventory
5fd5507f19f7a8b00e8fe1d154d0cc60e2856eec2e19b2bfa7213a3ed09941fc.
Full return in `/tmp/pi-m4-packet-density-integration-20261128T1430Z/paper-review-full.md`:
8d4c1af0a8c129e471aa6e533b9127f0328856186298af62c9f70d2f06655dfe.

Both complete guides, procedure and critic instructions were reused after
unchanged-hash checks. Read-only limits held. Existing guards were inspected,
not executed; no fresh build or transitive proof/axiom audit occurred. The
bounded literature-search history remains reported evidence and supplies no
originality claim. Parent 9e89e3/9562e7 read and reverified the report/sources.
Exact three-document production review against c92402d and affected checks
remain; the separately recorded consumer screen is unadopted.


Exact production review 14:31:55–14:32:45 passed with no D/I. Packet density
is closed at paper level; Q1–Q3 and the quantitative limit remain. All 162
diff lines reconstructed the three postimages; 10 manifest entries, 10 sources,
146 protected and 10 untracked hashes matched. Manifest
b891165007720496cd2ac5190e07d8b68bdd500a9937cb4a36925af74ea22e8c;
full return in the 1430 packet
342878b8296523a450d93eb54c5117384ad5c6b1a31e459166f7402e2328b524.
Both unadopted screens were read as records, without new independent
certification of their calculations or source applications. Both full guides,
procedure and critic instructions were reused after unchanged-hash checks.
Read-only limits held; executed checks and remote state remain caller evidence.
The parent reverified inventories and live owners before factual updates.
Final affected checks/publication remain due; C_odd/V/M4 stay open.


## Actual-entry discovery checkpoint — 2026-11-28 UTC

Scope: two evidence records against f88a742, with no mathematical-owner or
Lean change. The exact-pole/carry screen supplied no seed-specific consumer;
its countertest and source assessment remain unadopted. The complete report,
worker final return and preceding publication receipt are inventoried in
`/tmp/pi-m4-discovery-checkpoint-20261128T1447Z/`. Parent b7cd52 read the
report. The separate fresh-context time-selection investigation continues,
retaining the full phase, actual zero entry and common-window requirement.
Exact record review and affected checks remain; no V/M4 acceptance is claimed.


Exact record review 14:48:12–14:49:21 passed with no D. I1's precise
failure wording is implemented verbatim; Q1–Q3 remain open. All 61 diff lines
reconstructed both postimages; eight manifest entries, three sources,
147 protected and 10 untracked hashes matched. Manifest
8795cbc294801fb5194b5ac32feab88b43443876deafb0c32dadcf716b6ed364;
full return in the 1447 packet
463051627ebfe0160d0051dd37bd141bed8162ede89054105e9e203a68af4125.
Both complete guides, procedure and critic instructions were reused after
unchanged-hash checks. Read-only limits held. The screen's mathematics and
external source applications remain unadopted; executed checks and remote
state are caller evidence. Parent integrity verification preceded I1 and
factual updates. Final affected checks/publication remain due.

## Timing discovery checkpoint — 2026-11-28 UTC

Scope: two evidence records against fbb14d0. The 73-line timing screen and
full worker return record failure to obtain actual complementary-phase
control from total charge. The screen's calculations remain unadopted;
no mathematical-owner or Lean change is included. Parent af2bb3/bd62cd
read the report in full. The separate logarithmic point-exclusion inquiry
is prospective and retains the exact branch and single-orbit requirement.

The frozen packet is `/tmp/pi-m4-timing-checkpoint-20261128T1508Z/`, with
the source report, full worker return and preceding publication receipt
inventoried. Exact record review and affected checks remain due; no
mathematical certification or C_odd/V/M4 acceptance is claimed.

Exact record review by `/root/dyadic_grid_independent_review_0649` completed
15:08:01–15:08:39 with no D/I. Q1 same-window full complement, Q2 actual
entry/branch mechanism and Q3 C_odd/V/M4 remain open. All 63 diff lines
reconstructed both postimages; eight manifest entries, three sources,
147 protected and 10 untracked hashes matched. Manifest
6f86fe8acabd8445cddc916c5b93287e33264cf2d17f29859ec57d4f0e4e169c;
full return in the 1508 packet:
efc54cac6eb5ba7d978f397806f97430ff85fb3df528600232cb493cb1b64af4.
Both complete guides, procedure and critic instructions were reused after
unchanged-hash checks. Read-only limits held. The screen's mathematics
remains unadopted; check executions, later remote observations and early
worker observations remain caller evidence. Parent 9a12ef reverified all
inventories and live owners before factual updates. Final checks/publication
remain due; no mathematical-owner change or milestone acceptance is supplied.

## Logarithmic and Lambert source checkpoint — 2026-11-28 UTC

Scope: two evidence records against 5d56dfd; no mathematical-owner or Lean
change. Parent f935d2/167e3c read the full 155-line logarithmic and 73-line
Lambert reports. Both screens remain unadopted. The new external Lean
theorem's analytic hypotheses and absent build/audit remain explicit.
The reciprocal-series follow-on is prospective, not an adopted mechanism.

The frozen packet `/tmp/pi-m4-source-checkpoint-20261128T1523Z/` retains
both full returns, report/source inventories and the preceding publication
receipt. Exact record review and affected checks remain due; no C_odd/V/M4
acceptance or new mathematical certification is claimed.

Exact record review by `/root/dyadic_grid_independent_review_0649` completed
15:23:18–15:24:40 with no D/I. Q1 selected branch, Q2 actual prefix/residual
and Q3 reciprocal transfer/C_odd/V/M4 remain. The explicit external Lean
hypotheses were checked in the complete Main/PrimeInputs files and READMEs.
All 66 diff lines reconstructed both postimages; nine manifest entries,
six sources, five nested pinned files, 147 protected and 10 untracked
hashes matched. Manifest
813a63f05d8f73fff2bf08ede09d722c271b2786b28e70ea740edc53af0b0baf;
full return in the 1523 packet:
ca0ec6cdb97c4da774471e173cf5797dafed2d83e3c0267010b020a25f10f3d3.
Both complete guides, procedure and critic instructions were reused after
unchanged-hash checks. Read-only limits held. Neither screen calculation,
the Fischler source assessment nor the full external proof chain was
independently certified. Retrievals, check executions and remote observations
remain caller evidence. Parent cdc15c reverified all inventories and live
owners before factual updates. Final affected checks/publication remain due.

## Reciprocal-series encoding checkpoint — 2026-11-28 UTC

Scope: two evidence records against a03c155, with the complete 58-line
worker report and root's summed-block refinement. No Lean or mathematical
owner changes. The narrow question is whether exact dyadic encoding of a
contiguous block can coexist with a positive tail smaller than its grid
spacing in the specified reciprocal-pi families. General phase distribution,
large-tail wrap, actual preceding-prefix control and inversion transfer
remain outside the claimed exclusion. The fresh discovery inquiry is
prospective; no V or novelty conclusion is claimed.

The packet `/tmp/pi-m4-reciprocal-checkpoint-20261128T1536Z/` retains exact
pre/postimages, diff, scope and source inventories, complete worker return
and preceding publication receipt. Parent c1c586/6644f8 replayed scalar
checks only, with no actual coefficient samples. Review must distinguish
those checks from the universal paper argument. Exact review and affected
checks remain due; C_odd, V and M4 are still open.

Review by `/root/dyadic_grid_independent_review_0649` completed
15:36:39–15:39:29: no D; I1 explicit natural indices/normalization/depth
applied in immutable root-report v2, hash
4276ca127446993658d8367f3e62b859b0b5a8ad7a295d50f56bd9ee9f067ce6.
Q1 approximate encoding/large-tail wrap, Q2 actual prefix and Q3 nonlinear
transfer/C_odd/V/M4 remain. The complete return is `review-full.md` in the
1536 packet. Both reports' narrow universal arguments were checked against
the retained identities, separately from caller scalar-check receipts.
All 69 diff lines reconstructed; eight manifest entries, five sources,
147 protected and 10 untracked hashes matched. Manifest
e4ddf9e3248c410f543c18f3eaacc5bd0e1e3f3959998e8ab8b8e8bfe411f904.
Both complete guides, procedure and critic instructions were reused after
unchanged-hash checks. Read-only limits held; no fresh external-source proof
audit or Lean certification is supplied. Parent 98893a verified inventories
and live owners before I1/factual updates. Final checks/publication remain.

## Direct-inverse series checkpoint — 2026-11-28 UTC

Scope against3b1b1ee: the Catalan mathematical owner and two evidence records.
The direct integer series for pi/4, valuation, complex continuation, eventual
sign and exact-encoding exclusion require mathematical review. The analytic
perturbation must preserve precisely its stated properties while changing the
value; the exact hypergeometric identity is explicitly lost. The separate
affine/source screen is recorded without adopting its calculations or sources.

The frozen packet `/tmp/pi-m4-inverse-checkpoint-20261128T1555Z/` retains
exact pre/postimages, diff, protected/source inventories, complete worker
returns and preceding publication receipt. Root read all three reports,
inspected official DLMF formulas and the three transfer-source page images,
and replayed synthetic inverse/model checks (d21cac,76d57d), with zero actual
coefficient samples. Review must assess universal arguments separately from
those checks, including the Delta-domain and lost model hypotheses.
Exact review and affected checks remain due. No Lean, priority or V/M4
acceptance is asserted.

Review by `/root/dyadic_grid_independent_review_0649` completed
15:58:40–16:06:04 with no D/I. Q1 actual visits, Q2 approximate encoding and
large-tail wrapping, and Q3 a consumer of the lost exact identity remain.
The direct inverse and perturbation paper arguments passed; the affine/source
screen remains unadopted. All 139 diff lines reconstructed three postimages;
12 manifest entries, 11 direct sources, nested 17-file and 8-source inventories,
146 protected and 10 untracked hashes matched. Manifest
ddb3728939dc33ff0877de1cc0ebd220a4c3db602245fc2187bb8e6c75a5f526.
Full return in the 1555 packet:
376e5d52862cf9ac18658e7138b97b4396f2561c239c2ee1378203196eac9286.
Both complete guides, procedure and critic instructions were reused after
unchanged-hash checks. Preserved DLMF passages and all three transfer-page
images were inspected. Read-only limits held. Synthetic executions and
publication receipts remain caller evidence; no fresh proof of the retained
Ramanujan identity or transitive source chain, Lean certification or novelty
determination is supplied. Parent d5dedc reverified all inventories/live
owners before factual completion updates. Final checks/publication remain.

## Sol sparse-flat screen — 2026-11-28 UTC

Reviewer `/root/flat_review`, GPT-6.2 Sol / Medium, fresh context, completed
read-only mathematical review at HEAD `463f999`. Scope: immutable report
`/tmp/pi-m4-sol-dyadic-flat.xXxHRC/report-v1.md`, SHA-256
`3058eb1ad209e6df4761f3ce0ffab61db64dc2f5faaff1cc93cc89b0950f0c4c`,
and checker SHA-256
`0230eb306e890e3869f530b7351d257adde42cf58eea433350d316f399bc8d47`.
Production scope is solely the appended sparse-flat section of
[m4-fourier-windows.md](../m4-fourier-windows.md), relative to the pre-edit copy
in `/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-sol-integration-01mcd7_5/`.
Caller replay: `python3 /tmp/pi-m4-sol-dyadic-flat.xXxHRC/check-v1.py`, exit 0,
640 phase checks and 17,126 admissible-index checks; both scope hashes matched.
Baseline `lake build` and `lake env lean Test.lean` passed with pinned Lean.
No Lean changes. The separate pending Frobenius review is outside this scope.

Dispositions: no D. I1 accepted and applied to the production explanation,
retaining the v-dependent stronger bound; Q1 satisfied by the replay receipt
above with its finite/universal distinction. Focused transcription follow-up
is pending. The full first mathematical return follows.

> **Verdict.** The sparse perturbation is a valid paper counterexample to deriving selected dyadic hits from the stated combination of irrationality, identical frozen phases and complete-period grids, signed selected-shift estimates, positivity, and all fixed-order asymptotics. The perturbed recurrence avoids \(3/4,7/8\) at every index. It does not preserve rational-function forcing, and it establishes no new Lean theorem or result about V.
>
> **Defects:** None found.
>
> **Nonblocking improvement I1.** In `report-v1.md:69–83`, retain the \(v\)-dependence in the displayed estimate to make preservation of the Fourier owner’s stronger \(v=0\) bound explicit. The argument already gives \(\epsilon_F<16^v2^{-s/2}/16\). The pulse bound \(16^jT(N)<2\cdot16^{-s-2}\) is also below \(2^{-s/2}/16\) for \(s\ge32\). Thus the combined error is less than \(16^v2^{-s/2}/8\), which implies both the main DS bound and the sharper \(v=0\) bound. This is a clarification within the current scope, not a needed repair.
>
> **Open questions or missing evidence Q1.** The checker was inspected but not executed by this reviewer. The caller’s replay receipt should record the command, scope hash, exit status and counts. It verifies the finite checks only and is not needed to infer the universal inequalities from the formulas. No unresolved mathematical question blocks the scoped result.
>
> **Independent mathematical checks.**
>
> - For every dyadic \(N=2^s\), any included pulse is at most \(3N/4\). Its scaled contribution is \(16^{N-9n_k/8}\) with a nonnegative integer exponent, since \(9n_k/8\) is integral and \(N-9n_k/8\ge5N/32\). This proves equality of every frozen fractional phase, not just sampled ones. Integer translation also retains the reduced denominator and the full-period orbit of fractional phases.
> - The cited kernel yields \(L(n)=15/[4(8n+1)(8n+5)]\). At the smallest possible pulse, \(16^{-6}<L(48)\). Under doubling, \(L(2n)>L(n)/4\) while \(g(2n)=g(n)^2<g(n)/4\), proving positivity for every \(k_0\ge5\). The positive series for \(E_*\) gives the lower bound, and \(E_*\le E_F\) transmits the upper bounds. The geometric estimate on \(T(M)\) and the exponential bound on \(g(n)\) preserve all fixed-order expansions without transferring the all-order finite-remainder theorem.
> - In the DS range, \(h\le s/16\), \(64h\le(s+2)^2\), and \(4h(2\log_2(s+2)-1)\le s/2-4h\). Also \(j\le s(s+4)/16\le s^2\), and \(2^{s-1}\ge s^2+s+2\) follows by induction from \(s=32\). The first possible future pulse is at \(3N/2\) or later. Summing over all integers from there and dropping amplitude decay bounds the scaled perturbation by \(2\cdot16^{j-N/2}\). It adds to the positive DS error, so the sign is retained. The later positive tail contributes at most \(1/(64N^2)\), with the same \(N+j+1\) offset.
> - The shifted sparse base-16 digit string contributes a fractional part at most \(1/15\). The rational part is one of \(2/21,8/21,11/21\), and \(0<E_*(M)\le E_F(M)<1/150\). The lower margin after subtraction is exactly \(23/1050>0\), so there is no wrap even at \(M=0\). The resulting fraction is below \(11/21\). The sparse digit string defining \(D\) has infinitely many ones with unbounded gaps, so it is not eventually periodic. Finally, a rational-function difference would have infinitely many zeros and nonzero values, which rules out such a difference.
>
> **Scope and verification record.** Read-only review by `/root/flat_review` at checkout HEAD `463f999f9c874f9043f33bdf493cfb1a225bba4d`. Matched the immutable scope hashes under `/tmp/pi-m4-sol-dyadic-flat.xXxHRC/`: `report-v1.md` `3058eb1ad209e6df4761f3ce0ffab61db64dc2f5faaff1cc93cc89b0950f0c4c` and `check-v1.py` `0230eb306e890e3869f530b7351d257adde42cf58eea433350d316f399bc8d47`. Read `AGENTS.md`, the reviewer replacement and disposition procedure, both guides in full, the cited forcing and Fourier owner sections, and the relevant proof-plan and Lean consumer contracts. Guide hashes were `798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c` for the proof guide and `c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b` for the strategy/tooling guide. Baseline build and Test passes were supplied by the caller. No builds, probes, checker execution, edits, or Git mutations were performed by the reviewer. The paper argument was independently assessed against the established owner results, not kernel checked.

Focused integration follow-up completed. Full return:

> **Focused integration verdict:** The appended section faithfully transcribes the reviewed paper argument. The read-only diff showed only the 67-line append to `docs/m4-fourier-windows.md`. No defects or acceptance-blocking questions remain in that section.
>
> - **I1 implemented.** The stronger combined error bound is sound. The displayed j bound gives 16^j*T(N)<2*16^(-s-2)<2^(-s/2)/16. Adding epsilon_F<16^v*2^(-s/2)/16 proves the transcribed bound 16^v*2^(-s/2)/8, including v=0.
> - **Q1 resolved by caller receipt.** `python3 /tmp/pi-m4-sol-dyadic-flat.xXxHRC/check-v1.py` exited 0 with 640 exact sampled phase comparisons and 17,126 admissible-index checks on the matched hashes. I did not rerun it. The section correctly distinguishes those finite checks from the universal paper argument.
> - **I2, nonblocking wording and status.** Change “Their contributions to W_N are integers” to “Their contributions to W*_N − W_N are integers,” since the original prefix does not contain the pulses. Replace “Production transcription review is pending” with the completed status after recording this review. Neither change affects the mathematics.
>
> Reviewed only the appended heading against the supplied baseline and immutable report. The owner baseline SHA-256 was `db7c1d145972cab74fa515858ae6176238c9757fd888c4b213e32c76993d21e5`, and the reviewed owner SHA-256 was `93eba9ea1a1812a18aa2a7f557f7dd2f2b1d70f8aee53429dcbb1fe63bfb6aae`. No edits, builds, probes, or Git mutations were performed. The section makes no new Lean, actual BBP, or V/M4 acceptance claim.

Final disposition: I2 wording/status applied; no defects, remaining review
obligations or unresolved mathematical questions within this narrow scope.
The second return's formulas are transcribed in plain notation above; its
mathematical content is unchanged. The first-return pending status describes
the historical checkpoint and is superseded by this completed follow-up.

## Sol odd-packet screen — 2026-11-28 UTC

Reviewer `/root/packet_review`, fresh GPT-6.2 Sol/Medium, completed separate
read-only review of immutable report `/tmp/pi-m4-sol-odd-packet.GBiOHB/report-v2.md`
(hash `dd0b5be2a8e5f4c14428fd9673b2b5c5d826cedbd4cf6129dd62907a3df9e842`),
checker `check-v2.py` (hash
`1704045ea0d3b536cb327113a2647c7ee86bd0f3fb8120887516dc4e8dcd3b7c`),
and only the appended odd-packet owner section, against the preappend copy
in `/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-sol-packet-integration-38a7qvk1/`.
Baseline HEAD `7c82b73061a240c357ac9374f29bdcd5127f5f75`.
Parent replay `python3 /tmp/pi-m4-sol-odd-packet.GBiOHB/check-v2.py`, exit0:
704 exact small-anchor phase comparisons through N1024, prime257 at indices
24/28, nine LCM-divisor packet checks,17126 admissible-index bounds. No
actual BBP samples, new Lean file or kernel-checked universal claim.

Dispositions: D1 fixed and independently rechecked; I1 limited wording
accepted/applied, its optional local-identity refinement deferred because it
is not required for the selected-phase claim; I2 applied with explicit k=4
start. No open acceptance-blocking Q. The mathematical frontier stays V/M4
open. Full final review return follows (math notation rendered plainly).

> The v2 packet establishes the advertised paper diagnostic. Both constructions preserve all dyadic frozen phases, complete-period grids, the original signed DS window and transfer margin, positivity, irrationality, and every fixed-order asymptotic. The full repunit also avoids `(3/4,7/8)` at every recurrence index. The LCM divisor preserves the numerical prime-power envelope and proves selected-phase avoidance, not all-index avoidance. Both lose polynomial denominator height. Neither establishes actual BBP visitation or completes M4.
>
> The key bounds check out independently. Each completed pair contributes `−A` at its second endpoint and an integer thereafter. In the divisor variant, comparing maximal prime exponents with their sums minus pairwise minima proves the LCM lower bound. Its logarithmic lower bound is cubic in `k`, versus quadratic for log_16 N, so it gives both positivity and flatness. The disjoint digit blocks have infinitely many nonzero digits and arbitrarily long zero gaps, ruling out eventual periodicity. At admissible shifts the next packet has not started, and its scaled tail correction fits within the existing DS slack. At either changed endpoint, `Q | lcm(H,H*)` gives `H* ≥ Q/H`, which is superpolynomial.
>
> **Defects**
>
> - **D1, fixed in production.** The initial transcription used `D` in the full-repunit no-wrap argument without rebinding it from the preceding single-pulse example. The immutable packet already defined the correct `D`. The focused production diff now explicitly defines `D=C−C_*` as the sum over the new packets. I confirmed this closes the dependency. No remaining defects.
>
> **Nonblocking improvements**
>
> - **I1.** The production revision now correctly says the proof does not establish a comparable within-block digit bound. The immutable report’s “can be arbitrary” should be understood in that limited sense. The digits are determined by `A`, not freely chosen. A useful but nonessential refinement is the exact local identity: outside every `[p,p+d)` the two recurrences agree, including all selected `L+j+1`. Inside that interval the new phase is `fract(v_F(M+1)−16^(M−p)/Q)`. This follows directly from the inclusive prefix and isolates the only indices relevant to any future all-index LCM analysis.
> - **I2.** Qualify the production prime-257 witness with “when started at `k=4`.” The immutable report already does so. The fixed witness does not itself establish a breach for arbitrary delayed starts.
>
> **Open questions**
>
> None that block acceptance of the scoped diagnostic. All-index avoidance for the LCM variant is outside the claim, and V/M4 remain open.
>
> Read-only review covered the frozen report `dd0b5be2…f9e842`, checker `1704045e…3b7c`, cited F owner sections, and the production appendix relative to its supplied preappend copy. The focused D1 follow-up was inspected at production file hash `12fb5ca2…319d3`, on baseline HEAD `7c82b730…f5f75`. I read both adversarial guides in full, hashes `798c3cc9…667c` and `c4a04d75…ad3b`, and the replacement and disposition procedures. I inspected the checker but did not run it, build, probe, edit, or mutate Git. Caller receipts were exit 0 for 704 small-anchor phase comparisons, the prime-257 witness, nine LCM spot checks, and 17,126 admissible-index inequalities, with baseline build and `Test.lean` passing. These receipts neither evaluate large prefixes nor kernel-check the paper argument.

## Sol coefficient-height and finite-anchor screen — 2026-11-28 UTC

Separate read-only reviewer `/root/height_review`, fresh GPT-6.2 Sol/Medium,
completed review of `/tmp/pi-m4-sol-height-timing.ZhoWUQ/report-v2.md`, hash
`cf182c3e2bd25e72027f8593fc1c61d5635f85ab6c409676b008e4dd5c7fd3f0`,
and `check-v1.py`, hash
`a3e25ad8dc95f2bd36d2e17eaf5a997d8bf139b81b0201057b4ded6930771cc0`.
Production scope: only appended coefficient-height owner section, against
preappend copy `/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-sol-height-integration-sygztg8k/`.
Parent replay `python3 /tmp/pi-m4-sol-height-timing.ZhoWUQ/check-v1.py`, exit0,
10001 exact coefficient samples/moments,four CRT reconstructions,178 edited
phase checks at s=5..8 (below DS nonvacuity). Baseline build/Test passed.
Dispositions: no D; I1 quantifier wording, I2 grid-meaning clarification and
I3 CRT modulus reduction accepted and applied in production. The immutable
report is unchanged. No blocking Q. Full final return follows, math notation
rendered plainly.

> The exact coefficient-height calculation, both sharp rigidity thresholds, and the finite-anchor CRT construction are sound as paper results. For each prescribed initial segment and each sufficiently large qualifying dyadic anchor, a positive rational forcing can preserve all pointwise reduced denominators and the exact future while missing the selected frozen target at that anchor. This does not refute selected hits for the actual initialized BBP history or for a single fixed edit. V and M4 remain open.
>
> **Defects:** None.
>
> **Nonblocking improvements:**
>
> - **I1 — Quantifier wording.** At `docs/m4-fourier-windows.md:2517`, replace “a different finite-edited forcing for each N” with “the finite-edited forcing may depend on N.” The proof gives the latter directly. Pairwise distinct witnesses are also possible by ensuring the coefficient at the last mutable index N differs from A(N), using a positive integer increment if needed. No new check is needed for the wording change beyond comparison with the quantified claim.
> - **I2 — Grid wording.** At `docs/m4-fourier-windows.md:2536–2537`, say the period, grid depth, and strict discrepancy bound are preserved. The translated grid is based at 1/Q_N, so “grid remain unchanged” could be misread as equality of point sets. The generic grid theorem is uniform in the unit numerator, which is exactly what the argument needs.
> - **I3 — CRT handoff.** At `report-v2.md:103–105` and `docs/m4-fourier-windows.md:2528–2530`, it would help to spell out why merging classes modulo the prime powers in each b_n preserves the equations modulo p^e. If f=v_p(b_n), the weight has valuation e-f, so the summand only depends on x_n mod p^f. This is already implicit in the proof and implemented in the checker.
>
> **Open questions or missing evidence:** None that block acceptance of this scoped checkpoint. Actual selected-time hits are still unproved. No invariance of the sparse dyadic selection follows from the density argument.
>
> I independently reconstructed the pole and congruence calculations, both rational separation examples, and the CRT branches. In the one-mutable-top branch, no immutable top can remain because every immutable index has two mutable denominator repetitions. Thus the actual scaled prefix is a unit locally, forcing the target to be a unit as required. In the other branch two units suffice modulo every odd prime power. Positive representatives preserve reduction, and Q_N>1 eventually. The archived fixed-progression PNT result concerns the same inclusive reduced denominator, so s^2 log16-log Q_(2^s) tends to negative infinity. The generic grid contract depends on that denominator and a unit numerator, and the signed shadow depends on the unchanged future. For the separate density claim, a residue-class orbit closure with interior fills the circle under some iterate of x ->16^m x. Surjectivity then yields density in the other classes, so eventual periodicity of a rational phase shift and vanishing recurrence tails give the claimed unrestricted equivalence.
>
> Scope was the supplied hash-matched `report-v2.md` (`cf182c3e…fd3f0`), `check-v1.py` (`a3e25ad8…71cc0`), and only the appended `docs/m4-fourier-windows.md` section, compared with the supplied preappend copy. I applied `AGENTS.md`, the replacement/disposition procedure, and both complete adversarial guides. I inspected the archived denominator proof and checked grid/shadow contracts without opening the external PNT source or running checks. The 10,001 coefficient samples, moments, four CRT reconstructions, 178 frozen phases below the nonvacuous shadow range, and baseline Lean checks are caller receipts. No edits, builds, probes, Git operations, services, or delegation were performed.

## Sol actual two-anchor screen — 2026-11-28 UTC

Independent reviewer `/root/two_anchor_review`, fresh GPT-6.2 Sol/Medium,
reviewed `/tmp/pi-m4-sol-two-anchor.MmUfZr/report-v1.md`, hash
`4b59a37c3843f964785abbdfd1954bbbb3a03b65133d63691c37783e648a89a1`,
checker hash `a6d871cedae676cd21297dd0791b2f8f8853df5f3fa132b482313248c3e3e4b9`,
and only the actual two-anchor owner append against preappend copy
`/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-sol-two-anchor-integration-werud07s/`.
Caller replay `python3 /tmp/pi-m4-sol-two-anchor.MmUfZr/check-v1.py`, exit0,
9312 compressed segments,2433 p-local tests,1910 bands,72 branch fixtures.
Baseline build/Test passed; no Lean change. Dispositions: D1 rejected the
immutable report's unsupported exhaustion sentence; production excludes it
and the reviewer confirmed that repair. I1 accepted/applied, explicitly
naming16^L*z. Q1 actual canonical branch control remains open, without
blocking acceptance of the diagnostic. Full final return follows in plain
math notation.

> The two-anchor calculation is sound as a paper result. It establishes a signed near-identity for the normalized earlier-scale phases, an exact back-projection requiring the actual floor block, and log den(I_N)=10N+o(N) for the actual forward innovation. It proves no visit.
>
> **Defects**
>
> - **D1, resolved in production.** `report-v1.md:157–158` claims to exhaust “all identities obtainable” from normalization and the shadow. No class of identities or completeness argument is supplied. The production entry confines the conclusion to the displayed transfer and expressly disclaims exhaustive exclusion at `docs/m4-fourier-windows.md:2630–2631`. That resolves the overclaim without changing either result. No other defect found.
>
> **Nonblocking improvement**
>
> - **I1.** At `docs/m4-fourier-windows.md:2588–2591`, naming the integer as16^L*z in the identity16^j'*I_N=16^L*z-16^L*delta would make the amplification claim self-contained. The current nearest-integer caveat is correct.
>
> **Open questions**
>
> - **Q1, not acceptance-blocking for this screen.** There is still no signed estimate selecting or controlling the actual m on unbounded admissible anchors. A next test can fix h=1,v=0 and require an estimate for the canonical branch from actual inputs, rather than an average over alternative m. The denominator asymptotic alone cannot provide such an estimate.
>
> I checked the two segment signs independently. In the positive state, the first negative term dominates the geometric bound on all later positive terms. In the negative state,H(u)<=8/(8u+2)<8/(8u-1)=16g(u-1), which telescopes through the final partial block. For fixed eta, the finite nonzero segment numerators eventually avoid every p>eta*N, and the pole cofactors are units. The bands are (0,4] union(8,16] and (0,8], respectively. The fixed-progression PNT gives (10-eta)N+o(N) for0<eta<1, and the lcm cap gives O(sqrtN logN) for higher powers. The odd denominator is preserved by the dyadic multiplier. This differs from the earlier short-stencil bound both in lag and in exact old-prefix cancellation.
>
> I also traced the shadow to the checked K=3 remainder. Its kernel multiplied by N^5 converges pointwise to4u^3 and is bounded by4u^3. Thus the positive third moment gives the stated4*8^4*mu_3/N asymptotic, and delta>=epsilon suffices for divergence of16^L*delta, without a nearest-integer conclusion.
>
> I verified the exact report and checker hashes, read `AGENTS.md`, the replacement procedure, and both adversarial guides in full, and compared the production append against the supplied preappend snapshot. The reviewed append hash was `8598bb3c9b409b0944f9a8657160795fb84583a5ae8130bb157913b6d9cca588`. The replay counts and baseline build/Test results are caller receipts. I did not rerun them, re-audit the classical PNT proof, or test digits or visits.

## Sol optimal-remainder screen — 2026-11-28 UTC

Independent fresh Sol/Medium reviewer `/root/remainder_review` assessed
`/tmp/pi-m4-sol-optimal-remainder.AnJHWV/report-v1.md`, SHA-256
`8be18e2ca041454bb47948ea94e2884c96431a117602e1c11c2df42e5d4d3ca9`,
checker SHA-256
`2ccb8d996c14e9301fe86e4255c340c7a8714a203131966498dcefaf9c82eedf`,
and then only the optimal-remainder owner append against preappend snapshot
`/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-sol-remainder-integration-rqqvpzxg/`.
Caller replay `python3 -B /tmp/pi-m4-sol-optimal-remainder.AnJHWV/check-v1.py`,
exit0:12 masses,27 moments,1944 identities,18 finite brackets,992 bands.
Root also opened the DLMF5.11.7 primary source; Stirling is the only classical
external ingredient in this local estimate. Baseline build/Test passed.

Dispositions: mathematical review had no D. I1 applied explicit three
comparisons/lower and upper bounds. Transcription D1 closed-endpoint lower
bound was corrected to almost everywhere and independently rechecked;
I2 explicitly named P. No unresolved D/I/Q in this scope. No Lean theorem or
actual visit is claimed. Full returns, with plain math rendering, follow.

> **Verdict.** The paper argument establishes min_(K>=0)d_K(N)=Theta(16^-N/sqrtN) for the actual BBP tail, uniformly in the truncation order for the lower bound. For h=1,v=0, the resulting best absolute real forward error is Theta(N^(7/2)) in all three reviewed comparisons. This is not a modular obstruction or a visitation result.
>
> **D — Defects.** None. The density normalization and cell mass agree with the existing BBP representation. For K>=lambda*N/2, the band is on the side of N where (K-lambda*N)log(u/N)>=0. Each band contains floor(sqrtN) whole cells, and the argument uses only their positively supported subintervals. The small-order bound includes K=0. For fixed N>0, one positive-measure subinterval above2N gives a geometric lower bound in K, so a minimum is attained. Stirling gives an O(sqrtK) factorial prefactor and the external factor is O(N^-1), with the floor costing at most a constant. The checker’s geometric envelope is also sound. Its factor B decreases in u, and the adjacent-cell power growth is at most e<3 after the stated cutoff.
>
> **I1 — Nonblocking improvement, report line 56.** Specify the three approximants as using the later tail exactly, setting it to zero, or truncating it at the same order. State the matching upper bound explicitly for the last two. Omitting the later tail changes the magnitude by at most O(N^2) in either direction. Same-order truncation gives a multiplier between16^N-2^-K and16^N on16^j'*d_K(N). In each case K=floor(lambda*N) supplies the upper bound. This is a prose clarification, not a missing estimate.
>
> **Q — Open questions.** None blocking the paper estimate. Modular cancellation, independent truncation orders at the two anchors, and the margined target hit are outside the conclusion and remain unestablished here.
>
> **Coverage.** Read-only review of the exact report (`8be18e2ca041454bb47948ea94e2884c96431a117602e1c11c2df42e5d4d3ca9`) and checker (`2ccb8d996c14e9301fe86e4255c340c7a8714a203131966498dcefaf9c82eedf`), with repository HEAD `ba4057a3c02f2ab79825be42f8181b2c949e764e`. Read `AGENTS.md`, the replacement procedure, and both adversarial guides in full. The proof guide hash is `798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c` and the strategy/tooling guide hash is `c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b`. Inspected the existing density, remainder, two-anchor identity, dyadic transfer context, and pinned Mathlib Stirling statement. The caller supplied the DLMF source check, baseline build and audit passes, and checker exit zero with12 mass,27 moment,1944 identity,18 bracket,and992 band checks. I did not run those checks, edit files, or contact services. The finite replay is a sanity check and the new asymptotic estimate is not kernel-checked.

Full transcription follow-up:

> **D1 — New, low severity, `docs/m4-fourier-windows.md:2641`.** The transcription defines w on open intervals, then claims p>=1/2 on a closed subinterval where both endpoints actually have p=0. Restore “almost everywhere on[1/8,1/2]” from the reviewed report. The integral estimates and conclusions are unaffected.
>
> **I1 — Resolved.** All three approximants are explicit. The omitted-tail O(N^2) perturbation, same-order multiplier bounds, and choice K=floor(lambda*N) support both bounds in all three cases.
>
> **I2 — New, nonblocking.** Name the upper bound as p<=P when introducing it, since P appears in the factorial estimate at line2665.
>
> **Q — None.** The transcription preserves the uniform lower bound, the matching upper bound, and the distinction between absolute real error and modular or visitation claims. Review was limited to the appended section. No experiments or edits were performed.

Full final correction verification:

> D1 is fixed. The lower bound now holds almost everywhere, consistent with the zero endpoint values. I1 remains resolved by the three explicit forward comparisons. I2 is implemented by defining P before using it. No remaining defects, improvements, or open questions in the reviewed scope. This was a read-only verification with no new experiment.

## Sol sparse-contract screen — 2026-11-28 UTC

Independent fresh Sol/Medium reviewer `/root/sparse_review` reviewed immutable
`/tmp/pi-m4-sol-sparse-contract.dxtUkY/report-v1.md`, hash
`0cf9568c6d81b1be90f3f8decb98107976b6f0cf2192df084bde85ec049f3059`,
checker hash `11332deb0a1bfdd469e3289df50bd17a499b03132863f07e26309c009f74b8b3`,
and only the generic sparse-time owner append relative to preappend copy
`/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-sol-sparse-integration-obcgqlvx/`.
Parent replay `python3 /tmp/pi-m4-sol-sparse-contract.dxtUkY/check-v1.py`,
exit0:481 shift/gap,455 count,5689 cells,630 affected-block fixtures and one
circular bound. Baseline build/Test passed; no Lean edits or actual BBP census.
Dispositions: no D. I1 production now explicitly says unrestricted late hits
and sufficiently late selected misses persist under vanishing circular error;
no perturbed normality claim. I2 immutable “increasing h” phrase is not adopted
and applies only while j<=s^2. Q1 actual BBP margined placement remains open.
Full final review return follows, with plain mathematical notation.

> The generic separation holds. A base-16 orbit can visit every open interval arbitrarily late while missing(3/4,7/8) at every index2^s+j with s>=32 and0<=j<=s^2. This covers all shifts permitted by the checked transfer. It does not establish anything about whether the actual BBP frozen prefixes hit those targets.
>
> **Defects:** None found. I checked the zero-based indexing, strict cylinder endpoints, protected-set and gap counts, normality-preservation bound, and circular-distance argument.
>
> **Nonblocking improvements**
>
> - **I1 — Production, lines2733–35.** State explicitly that vanishing circular error preserves unrestricted late visitation and the miss at all sufficiently late selected indices. Finite initial errors can create early selected hits, and an arbitrary perturbed sequence need not itself be a radix orbit.
> - **I2 — Immutable report, line38.** If reusing the phrase “merely increasing h,” qualify it to shifts that remain within j<=s^2. Production already omits that phrase.
>
> **Open question**
>
> - **Q1 — Actual BBP placement.** For each target and threshold, the checked route still needs an admissible anchor and shift whose actual frozen phase lies in(a+e_s,b). This is open but does not block acceptance of the generic separation.
>
> I verified both supplied hashes, read both adversarial guides and the replacement procedure, inspected the Lean signature and audit guards, and confirmed that the production diff only appends the scoped section. Build, test, and finite-check results are caller receipts, not independently rerun. No files or Git state were changed.

## Sol growing-Gaussian screen — 2026-11-28 UTC

Independent fresh Sol/Medium reviewer `/root/gaussian_review` assessed
`/tmp/pi-m4-sol-gaussian-tail.ksdHCf/report-v1.md`, hash
`dce29635657ebc57287984d36b05045e36768d6cdcc67ccf403db4787bd30390`,
checker hash `3a93ddee05758c21428bcc1b48bb7c459d9f2c018f1ae4d81a02b642d725bb5a`,
and only the growing-Gaussian owner append against preappend copy
`/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-sol-gaussian-integration-ac8w47pp/`.
Parent replay `python3 /tmp/pi-m4-sol-gaussian-tail.ksdHCf/check-v1.py`,exit0:
25 moments,78 orthogonality,12 norms,288 rational evaluations/tail brackets/
signs,24 one-node identities. Root inspected the existing Gaussian owner and
DLMF3.5.19–20/3.5.27 (alpha0 monic norm) primary pages. The direct proof
handles gaps in the actual measure and does not need the unbounded mean-value
remainder. Baseline build/Test passed, no Lean edit.

Dispositions: no D. I1 optional equivalence of unbounded placement obligations
after target shrink is deferred: the one-way consumer is the accepted scope,
and proving equivalence would not supply placement. Q1 actual margined hits
remains open, without blocking the analytic estimate. Full returns follow,
math notation rendered plainly.

> **Verdict:** The growing-order Gaussian rule gives a valid, strictly one-sided rational enclosure for the actual double-anchor forward error. Its width tends to zero uniformly over the later selected shifts. The same-order predictor supplies a valid conditional recurrence hit, but does not establish any actual selected placement or advance V/M4 to acceptance.
>
> **Defects:** None found. The proof uses the existing Gaussian rule. The direct Hermite argument handles the measure’s gaps without a mean-value remainder, and the Laguerre norm bound applies at growing order without using a fixed-order asymptotic. The factor9/25 after amplification by16^N checks out. The consumer correctly applies `dyadic_frozen_prefix_hit_transfer` at t=s+1 with recurrence index2N+j'+1.
>
> **Nonblocking improvement I1:** In `report-v1.md:71–75`, consider stating that the universal, arbitrarily late selected-placement obligations for the predictor and the earlier raw prefix are equivalent after shrinking target intervals. The forward direction is already given. For the reverse, take a strictly interior target(a',b'), use the old raw-prefix condition there at an arbitrarily late admissible shift, and take the uniform enclosure width B<min(a'-a,b-b'). Subtracting an error in(0,B) then cannot cross an integer and puts the predictor in the claimed margin. This is an optional clarification of what the analytic gain does and does not buy, not a new placement argument or a prerequisite for accepting this screen.
>
> **Open question Q1:** What BBP-specific arithmetic input forces actual rational predictor placements in(a+dyadicShadowError(t),b-B) at arbitrarily late admissible shifts for every target? The first missing step is a placement argument on the selected set for actual initialized phases, with the margins retained. Approximation accuracy, rationality, a finite witness, or full-period coverage alone cannot discharge that obligation. This blocks V/M4, not the paper enclosure.
>
> I verified both frozen hashes and read `AGENTS.md`, the replacement procedure, and both adversarial guides in full. I inspected the checker, the existing Gaussian rule, the prior truncation comparison, and the checked transfer statement. The two guide hashes are `798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c` and `c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b`, respectively. The checker replay, source inspection, and baseline Lean checks are caller receipts, not independent executions. No arithmetic-height or distribution advantage is established, and the new enclosure is paper mathematics.

Full focused transcription return:

> Production transcription review complete. The diff adds only the72-line section “Growing Gaussian order gives a one-sided forward predictor” in `docs/m4-fourier-windows.md`. The append preserves the same rule, uniform bound, same-order signed error, and conditional transfer with the correct margin and recurrence index. It introduces no universal placement claim.
>
> - **Defects:** None found.
> - **Nonblocking improvements:** I1 remains deferred. The one-way consumer is the accepted scope, and the reverse implication would not prove actual placement. The receipt’s “review is pending” wording can now be updated to mark this review complete while retaining V/M4 as open.
> - **Open questions:** Q1 remains open. The actual initialized predictor has not been shown to hit each target at arbitrarily late admissible shifts. This does not block the paper enclosure.
>
> Read-only comparison against the supplied preappend file and reviewed packet. The baseline SHA-256 is `96e1ac2b3985db9bafd490bd86f4f0c70b80f12abe694e7d68dc9bf017a887`, postimage SHA-256 is `da5cf05d1b3b905617606888fc12ed14dcd3adc54fc53bb904c0e73ca3af61e7`, and append SHA-256, including its leading blank line, is `434cd46fe24d17551650d0957e96bcfc4fb988f13a285535aa049f5b158e58c5`. No other production changes reviewed. Source inspection and executed checks remain caller receipts.

## Sol Gaussian dyadic-arithmetic screen — 2026-11-28 UTC

Independent fresh Sol/Medium reviewer `/root/gaussian_arithmetic_review`
reviewed `/tmp/pi-m4-gaussian-dyadic.krhPyQ/report-v1.md`, hash
`b4bbae9f0793e940cd7bfc104ef4113366955f62c2c8c500329b3c2cac7838f0`,
checker hash `89a5ec448bacedc9af2f2bef191e01ce648a53efc35701e65251a4cf38d2ab2c`,
and only the uniform odd-denominator owner append against preappend copy
`/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-sol-dyadic-arithmetic-integration-uhbkbkev/`.
Caller replay `python3 /tmp/pi-m4-gaussian-dyadic.krhPyQ/check-v1.py`,exit0:
33 moments,289 Gram entries,68 translation fixtures,16 coordinate-solve pairs,
80 correction values. Baseline build/Test passed; no Lean changes.
Dispositions: no D; I1 accepted evidence clarification: two correction
formulas share moments and p_m and are algebraic consistency checks, not an
independent real quadrature validation. Q1 cancellation in combined sums and
actual interior placement remains open. Full returns follow in plain notation.

> **Verdict.** The paper argument establishes v2(R_m(N))>=2-floor(log2(2m-1)) and oddDen(R_m(N))>256N^2/2^floor(log2(2m-1)) for positive integers m,N. At m=N=2^s, no power of16 clears the isolated correction at either N or2N.
>
> **Defects.** None found. The normalization uses dx=ds within each layer, and the real geometric sums give a finite rational functional before any reduction modulo2. Translation is the identity modulo2 in Legendre coordinates because v2(2^a/a!)>=1 for a>=1. The Gram solve in those coordinates and the subsequent monomial reduction are distinct and valid. Quadrature scaling cancels as64/8^2=1, and the strict upper bound on the positive correction gives the strict denominator bound.
>
> **I1 — Nonblocking evidence clarification.** Report lines149–155 and checker lines108–114 give two valid formulas for each correction, but they reuse the moments and p_m. Call this an exact algebraic consistency check, not an independent validation of real Gaussian quadrature. The second formula follows from-(C/p_m)', where C is the integrated divided difference.
>
> **Q1 — Open beyond this claim.** Report lines135–146 correctly leave cancellation in the innovation or corrected prefix, and nonzero-residue interior placement, unresolved. A stronger arithmetic claim would first need a direct congruence or cancellation analysis of the combined predictor. A large odd denominator alone gives no useful distance from an integer. This does not block acceptance of the isolated-correction result.
>
> **Scope and evidence.** Reviewed frozen `report-v1.md` (`b4bbae9f0793e940cd7bfc104ef4113366955f62c2c8c500329b3c2cac7838f0`) and `check-v1.py` (`89a5ec448bacedc9af2f2bef191e01ce648a53efc35701e65251a4cf38d2ab2c`) in full, with the existing Gaussian construction and predictor as context. Read `AGENTS.md`, the replacement procedure, and both adversarial guides in full. The guide hashes were `798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c` and `c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b`. I checked the hashes and argument by read-only inspection, including an initial branch/worktree status read. The finite replay and baseline Lean checks are caller receipts, not reviewer executions. There is no new kernel-checked result or phase, digit, or visitation evidence.

Full focused production return:

> The production append faithfully transcribes the reviewed result. It preserves the uniform valuation and odd-denominator bounds, exact non-clearing at the two isolated dyadic evaluations, and the distinction between Legendre-coordinate and monomial reduction. It makes no claim about cancellation or placement for the combined predictor.
>
> - **Defects.** No mathematical or transcription defects. Line2897 still says the independent review is pending. Update that status when recording this receipt, while leaving M4 open.
> - **I1.** No new issue. The append describes two coordinate solves and reports80 correction values without implying independent quadrature validation. The receipt should retain the distinction that the two correction formulas are an algebraic consistency check using shared moments and p_m.
> - **Q1.** Unchanged. Combined-predictor cancellation and interior placement remain unproved, and neither blocks the isolated result.
>
> Read-only comparison found one append, `docs/m4-fourier-windows.md` lines2831–2897, with no preceding changes against the supplied snapshot. The append SHA-256 is `66c3472b9a92bfb0dc1d555c8c1958128823cc6b5a1ffbd591e6d90d05a5ccae`. The reviewed full-file SHA-256 is `db41adc95ed5d2d87bdb68da9321769a03eb6b85ece94bbd3fac0794d3743cae`. The replay remains caller evidence.

## Sol combined-Gaussian cancellation screen — 2026-11-28 UTC

Independent fresh Sol/Medium reviewer `/root/combined_review` assessed
`/tmp/pi-m4-combined-gaussian.IV7zLb/report-v2.md`, hash
`940af9e71cb50c9b08afed1424292c2b3fd9c68a9cc2bb383853e97c53a86208`,
checker hash `410f7be8a77a6251606f4a6194e382583f4cb5bbdd086ee09ef45a2d37f96d9b`,
fixtures hash `e5e444cb12faeb711060e4fbfc33bdfbad7e179d1a74155a2c46af0cccc2f730`,
and only the combined-cancellation owner append versus preappend snapshot
`/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-sol-combined-integration-ia2_d9e2/`.
The earlier immutable v1 has formatting escape damage and is superseded by
v2's plain notation; no mathematical claim or checker was changed. Parent
replayed the checker with captured stdout: exit0, full output byte-identical
to frozen fixtures, all three scope hashes matched. Five N=1,2,4,8,16 fixtures
include actual factor3 cancellation at N=4. No prime factoring or phase/digit
census. Baseline build/Test passed; no Lean changes.

Dispositions: no D. I1 optional removal of redundant leading-unit hypothesis
and cheaper local residue/derivative screening deferred: stronger explicit
hypotheses are correct, and no prime screen is adopted in this task. Q1
uniform good-prime/non-clearing and Q2 actual placement remain open. The
next research question changes to global avoidance rather than extending
more denominator-only criteria. Full final return follows in plain notation.

> **Verdict.** The combined-predictor valuation rule, odd dilation resultant, order-dependent overlap bound, and conditional even-pole rule are sound. The five fixtures support the stated finite results, including loss of exactly one factor of3 at the initialization–old-Gaussian tie at N=4. Nothing in the reviewed material proves uniform non-clearing, controls admissible timing, or establishes V/M4.
>
> **Defects.** None.
>
> **Nonblocking improvements.**
>
> - **I1 · Local criterion, report lines117–149.** The leading-coefficient unit hypothesis follows from integral moments through degree2m-1 and a unit det H_m. Solving the monic orthogonality equations over Z_(ell) gives integral monic coefficients. If the primitive integer polynomial’s leading coefficient were divisible by ell, all its coefficients would then be divisible by ell, contradicting primitivity. For a specific candidate prime, the global resultant exclusions can also be replaced by checking the two evaluation residues directly and checking the derivative only at a sole root, if present. These are optional simplifications for future prime screening. The current stronger hypotheses are correct. No screening was run.
>
> **Open questions.**
>
> - **Q1 · Uniform non-clearing.** The bound involves order-dependent factors. The good-prime route still needs arbitrarily large dyadic orders admitting a prime in the stated class and range with the required local avoidance, or another sufficient mechanism. A finite replay cannot establish this. This remains open without blocking acceptance of the conditional result.
> - **Q2 · Actual placement.** Non-clearing does not establish the error-margined interior condition at an admissible shift. A route to V still needs the actual predicted phase in the required interval for every target at arbitrarily large permitted anchors. Denominator growth or the exclusion of an exact integer does not resolve that obligation.
>
> **Evidence and scope.** I checked the three frozen hashes against the request and compared the appended production section against its supplied preappend snapshot. The last production version inspected has SHA-256 `45d2c369f82f27758ec263ee3f79f1a224c39a323b47a01c987878ba64f5c8b3`. I read `AGENTS.md`, the replacement procedure and disposition contract, and both adversarial guides. I traced the checker’s exact rational arithmetic, the normalization from the prior appendix, the degree-drop convention in the mod-2 resultant, and the Hankel and derivative arguments. The five-fixture replay and baseline Lean build/Test results were caller receipts, not independently rerun. No edits, builds, probes, services, or Git mutations were performed. The paper arguments are not new kernel-checked Lean results.

## Sol global-cut erasure screen — 2026-11-28 UTC

Independent fresh Sol/Medium reviewer `/root/global_erasure_review` assessed
v1 in `/tmp/pi-m4-global-cut-erasure.q7aAA1/` and only the new global-cut
owner section in `docs/m4-crt-phase.md`, against preappend snapshot
`/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-sol-global-erasure-integration-0ra4fbd0/`.
D1 found the wrong offset4 coefficient in the finite F comparison; original
v1 artifacts remain immutable and are superseded for evidence by v2:
report `1a2d9921d29a8b5771bc0c9c5bb034e5e36a0531818d61207e0b01138a6a2f6e`,
checker `9c9cdc2805f5702a84b9326d72cfa46098d4bc233728e1baecb3cd2c97dddf20`,
receipt `95ac74389b2e5e29f383916383a789e51154cff3458a3b397df972619a335296`.
Parent corrected1/4 to1/2 at F offset4 and added coefficient-sum0 and
weighted-sum-15 guards. Captured v2 replay exited0 with3245 checks and was
byte-identical to the frozen v2 receipt; cut and all fixture results were
unchanged from v1. Actual A fixtures and the paper residue proof were unaffected.
Baseline build/Test passed; no Lean changes.

Dispositions: D1 corrected and separately rechecked; I1 least-index and m>=T
qualifiers applied/rechecked; Q1 no premature split/placement remains open.
The single-edit conclusion is restricted to the exact complementary-entry
lattice, not all p-free entries. Full review and correction returns follow,
math notation rendered plainly.

> **Verdict.** The paper argument establishes conditional synchronization of canonical cut floors for the two compensated edits. In the exact D_m^-1*Z entry lattice, the best first-split index has conditional scale6m/log16. The unconditional upper bound and the prior denominator asymptotic put that split strictly before the next injection at lag3m for sufficiently large primes. Neither result supplies a premature split or an actual target visit. V/M4 remain open.
>
> **Defects**
>
> - **D1 — Exact-fixture mismatch, high confidence.** `check-v1.py:9` uses offset-4 coefficient1/4, whereas archived F uses1/2 (`docs/m4-rational-forcing.md:97`). Thus v1 does not literally replay the archived F. All four tested residues nevertheless carry over mathematically: every affected denominator8i+4 for i<=m is a p-unit, including p+3 at m. The paper comparison and all actual-A tests are unaffected. Preserve v1 and either record this evidence limitation or freeze and replay a corrected checker.
>
> **Nonblocking improvements**
>
> - **I1 — Make the production split rule and tail restriction explicit.** In `docs/m4-crt-phase.md`, say the first split is the least j satisfying the appropriate signed test. Restrict the gap-based floor and increment agreement, including the pure-deletion estimate, explicitly to m>=T. The packet already makes these distinctions. This is a clarification of the transcription, not a change to the argument.
>
> **Open questions**
>
> - **Q1 — The missing arithmetic placement.** No supplied result yields a split where16^j*abs(eta)<delta. The signed test requires actual one-sided cut placement, not just the fresh residue or a second denominator injection. The smallest meaningful next test is whether interacting injections constrain a selected numerator strongly enough to force that one-sided inequality. This blocks the proposed visitation implication, not the bounded paper result.
>
> I reviewed the frozen v1 report, checker, and receipt, verified their supplied hashes, and inspected only the named production append against its preappend snapshot. I read `AGENTS.md`, the replacement procedure, and both full adversarial guides. I independently checked the endpoint inequalities, ceiling bounds, same-side monotonicity, lattice restriction, actual and F residue arguments, and the Fermat-factor order argument. The denominator asymptotic was used as the reviewed paper dependency, not re-proved. The3243-check replay and build/Test results are caller receipts. I ran no replay, builds, or probes. Finite fixture minima are not evidence of an eventual hole.

Full focused correction return:

> Focused recheck complete. D1 is resolved. The v2 coefficient table matches archived F, and the receipt adds the two normalization checks without changing any fixture result. I verified all three v2 hashes against the production append. The3245-check replay is caller evidence, not an independent rerun.
>
> I1 is implemented. The append now defines the first split as the least qualifying index and explicitly restricts gap-based agreement and the pure-deletion estimate to m>=T.
>
> No defects or new improvements remain in scope. Q1 remains open: the argument does not force a premature split or establish an actual visit. That does not block acceptance of the bounded paper result.

## Sol joint-erasure compatibility screen — 2026-11-28 UTC

Independent fresh Sol/Medium reviewer `/root/joint_erasure_review` assessed
`/tmp/pi-m4-joint-cut-erasure.ohPFSI/report.md`, hash
`441e0d99c9410a2abe96679688a30202f3b8ac97c2c2357502c960584876cbf8`,
checker hash `a4b178384b376437b21ddbce81c46602f2e1ad4c7cdb55fd6b07fe72031ed27b`,
replay hash `e0e71de4dcb6a8a0383a5d62c83ff5125a8362f96f72857ab9b955838f2c0967`,
and only the joint-erasure owner append against preappend snapshot
`/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-sol-joint-erasure-integration-l_s6u3w9/`.
Parent captured replay exited0 and matched frozen stdout exactly:22977 checks,
three clusters and all twenty sign patterns, finite fixture margins only.
Baseline build/Test passed, no Lean changes.

Dispositions: initial mathematical review had no D. Focused transcription
D1 misstated earlier reinjection time and ambient divisibility; corrected to
4m_j>=4m>M and the exact ambient induction, then independently rechecked.
I1 fixed span/threshold quantifiers and I2 existence-versus-all-edits wording
applied/rechecked. Q1 nearest-only case and actual visitation remain open.
Full returns follow, math notation rendered plainly.

> **Verdict.** No blocking defect found. The frozen argument establishes that, under the actual eventual cut gap, a fixed finite cluster of fresh primes admits successive complementary-lattice edits with any prescribed signs that preserve the cut floors through m+floor(cm) for every fixed c<6/log16. The selected primes all remain absent from the edited denominators through4m-1. The common envelope gives an unconditional upper bound with the same leading scale for the best first-split lag in this class. Neither bound establishes a visit or decides the prescribed nearest-only algorithm.
>
> **Defects.** None found. I checked the following implications independently.
>
> - In `report.md:22–36`, freshness follows from the ambient divisibility bound on the previous state and the other three current summands. The unedited comparison denominator is exactly p_i*D_i, and the edited denominator divides D_i. Later grid edits cannot introduce a prime absent from the unedited state. The next ordinary multiple occurs at4m_i, since2p_i and3p_i have ineligible offsets modulo8 and4p_i=8(4m_i)+4.
> - In `report.md:34–42`, the estimate for D_i uses the stepwise denominator-loss bound and only the earlier unit choices. The Möbius count then supplies a current unit on either side within subexponential width. No current-unit assumption is used to prove that its search interval suffices.
> - In `report.md:46–52`, the global margin controls floors, not interval avoidance by the comparison. At M, the actual and comparison denominators differ in support at p_r, so the common E^-1*Z lattice separates their states by at least1/E. Once the difference is amplified to one, even cut floors with no margin cannot coincide. The fixed-progression PNT and disjoint-tuple averaging in line11 suffice for arbitrarily late clusters without a short-interval estimate.
>
> **Nonblocking improvement.** I1 (`report.md:11–16`) State the quantifier on span explicitly. For every fixed r and span constant C, the estimates apply for all sufficiently large m to clusters with M-m<=C logm. The PNT supplies arbitrarily late clusters for some such C=C(r). This separates uniformity within a span bound from existence. It is a wording clarification, not a change to the proof.
>
> **Open question.** Q1 (`report.md:42,56`) The nearest-only case remains open and does not block this diagnostic. A precise sufficient check for a prescribed nearest path would be a subexponential upper bound for the successive numerator gcds gcd(x_i,D_i). Their logarithms are the extra denominator losses the unit construction avoids. The present replay does not test such an asymptotic bound.
>
> **Coverage.** Read `AGENTS.md`, the replacement procedure, and both adversarial guides in full. Verified all three supplied SHA-256 hashes and inspected the frozen report, checker, replay, and relevant local denominator and PNT references against checkout HEAD `bc333ab2ce4145913405bd14bcb661f30f6bab81`. The22977 checks, byte-identical replay, and passing baseline Lean checks are caller receipts, not reviewer executions. The three finite fixtures cover all twenty sign patterns and use finite cut minima only. This is a paper-level review conditional on the cited asymptotic inputs, with no new Lean result.

Full focused transcription review:

> **Focused review verdict.** The production append preserves the frozen result except for one reinjection-index error in transcription.
>
> **D1 — Correct the prime-support argument at `docs/m4-crt-phase.md:950–956`.** An earlier erased p_j reinjects at4m_j<4m_i when j<i, contrary to the assertion that earlier removed primes do not recur before4m_i. The needed bound is4m_j>=4m>M for sufficiently late clusters. Also state ambient divisibility directly. Ordinary forcing can add primes and exponents within the current ambient lcm, while grid edits have denominators dividing the unedited denominator. These corrections recover the frozen argument without changing the result.
>
> **I1 — Resolved.** The append fixes r,C before taking the late-cluster limit and separates that uniformity from PNT existence for some C(r). The floor-matching threshold also depends on the fixed c,T,delta, so the opening uniformity sentence can be limited to denominator estimates or name those parameters.
>
> **I2 — Nonblocking clarity at lines999–1000.** Say the result rules out a mandatory premature split for every choice in the flexible grids, even within each prescribed sign pattern. It does not show that each edit succeeds.
>
> **Q1 — Still open and nonblocking.** No nearest-only denominator-loss estimate or exact orbit visitation follows. The append retains that limitation and does not assert an actual global hole.
>
> Scope was the append only, compared against the supplied preappend snapshot. The appended byte span starts at line929 and has SHA-256 `ce8774cf1d40f9ed0c4dbbe9620a6cad582583f7000c12d5bef6fecbe6eb46bc`. No checks were rerun. The caller’s exact replay remains a finite fixture receipt.

Full final correction verification:

> Focused recheck complete. D1 is resolved. The append now states the ambient divisibility induction correctly and uses4m_j>=4m>M for earlier erased primes. I1 and I2 are implemented. The span bound is fixed explicitly, the floor threshold retains its dependence on c,T,delta, and compatible edits are asserted to exist for each sign pattern without claiming every edit succeeds. Q1 remains open and nonblocking. The nearest-only case is outside the result.
>
> No new defects found. The corrected append matches the frozen conditional argument. The appended span has SHA-256 `ef86b982fa6948a9711dd1a46d312f0fbffc599deff7cb1baa2861abc83725f3`. I compared it read-only against the preappend snapshot and did not rerun checks.

## Sol synchronized-lift norm screen — 2026-11-28 UTC

Independent fresh Sol/Medium reviewer `/root/branch_norm_review` assessed
v1 in `/tmp/pi-m4-branch-aware-norm.DEjqfB/` and only the synchronized-lifts
append to `docs/m4-language-auxiliaries.md` versus preappend snapshot
`/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-sol-branch-norm-integration-hg3ytukr/`.
Original scope: report `0ec1a31bbbb2c39ca73f1206fa6a37f6da42194100a64bf518a8e453ce29cc7e`,
checker `b0e1ea81795d53bef0f0ad39314f6d2e586e0ebfa8d47764bea6f4ee7d9ca3c5`,
replay `79566e96f68b62ce94adaf95159021dfc407667700f3359bf6cd9649017433cc`.
I1 identified weak cofactor-branch coverage, addressed in immutable v2:
report `866ccd94a6bfe27aa4b620a8a5e3088b030d2ffb0fda4b225965d0d14587b5c1`,
checker `b3e7dd03643e953958cbf1a729964e1a128fd56de569cf830969aa8ebafc91e2`,
replay `e1e6fc2f0193660d6c3c1520d60a49c45841bc10f6145e4e0d9ec9f62ff7f71f`.
Parent replay exit0 expanded12330 to14876 assertions:24 true self-cases,
822 matching-p/different-cofactor cases and a required such case at every
prime. The mathematical report is unchanged apart from evidence clarification;
v1 remains immutable. Baseline build/Test passed, no Lean changes.

Dispositions: I1 fixed/rechecked. Production D1 omitted m>=T for initialized
positivity; restored/rechecked. I2 disjoint-arc inequality distinguished from
containment and rechecked. Q1 actual cofactor spacing remains open. All time
identification statements concern phases, not injectivity of scalar ratio
values. No global gap or actual hit is asserted. Full returns follow in
plain mathematical notation.

> The scoped paper argument is sound. At three actual quiet returns, the symmetric ratio is an algebraic unit of relative norm one. Under the stated eventual cut-gap hypothesis and size conditions, its initialized product is positive and1-Theta_delta(p^-2), while one common relative embedding makes all three factors negative. For p=9 mod16, that embedding can be chosen outside<16>, so none of its three conjugate phases is an actual quiet-time phase. This rejects exact phase identification as the proposed transfer step. It does not rule out ratio-value coincidences or settle visitation.
>
> **Defects:** None. The unit argument includes beta=1 through ratios of geometric sums, without treating the individual factors as units. The coprime conductors exclude zero denominators and arc endpoints. The signed candidate arcs stay disjoint, and the quiet-time criterion requires both the matching p-component and equality of the cofactors modulo one.
>
> **Nonblocking improvement I1** — `check-v1.py:120–128`. In all six fixtures that exercise the time criterion, the selected k lies outside<16>. The783 criterion checks therefore never reach a matching p-component and cannot detect omission of the cofactor condition. If extending the replay, add a true self-identification and require a case with k in<16>, matching p-component, and differing cofactors modulo one. This is an unrun test suggestion, not a gap in the paper proof.
>
> **Open question Q1** — `report-v1.md:151–162`. The proposed next screen still needs an actual cofactor-spacing bound. For targets of width w, extending this fixed-component covering approach beyond three returns also needs enough returns. The full quiet block has exactly3m/d such return indices, and a maximum gap strictly below w requires more than1/w distinct points. The proposed exact three-return screen can inform the next route choice but cannot establish arbitrarily late hits. This does not block the diagnostic.
>
> **Coverage:** I read `AGENTS.md`, `docs/gemini-review.md`, and both adversarial guides in full. The proof and strategy guide SHA-256 hashes were `798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c` and `c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b`. All three scoped artifact hashes matched at baseline `35cb262c989dd2f77f17802c4ee58e9138e24c83`. I inspected the proof, checker, and replay, and did not run builds or probes or make changes. The replay exit zero,12330 assertions across eight finite blocks, and baseline build/Test passes are caller receipts. They neither kernel-check this paper argument nor establish an eventual hole.

Full focused v2/production return:

> The v2 replay resolves I1. It records24 true self-identifications and822 matching-p, differing-cofactor cases, with the latter branch required at each of the eight primes. All six artifact hashes matched, v1 remains unchanged, and the v2 report makes no mathematical changes.
>
> **D1 — Production append, near-line1868.** The initialized positivity and near-one estimate omit m>=T. The assumed gap holds only from T onward, and the first return is m. Restore m>=T alongside1/p<delta, as in the reviewed packet. This affects the production statement, not the packet or the unconditional negative-conjugate construction.
>
> **I2 — Production append, near-line1876.** The inequality65<p proves containment of the arcs in(0,1), not disjointness. Cite5h<3h_next for consecutive listed values to justify disjointness. The arcs themselves are correct.
>
> **Q1** remains open and nonblocking for this screen. No actual cofactor-spacing bound or visitation result follows. The production phase criterion correctly disclaims scalar-ratio injectivity.
>
> I inspected only the specified production append against its preappend copy and the v1-to-v2 artifact changes under the prior review guides. I did not rerun the checker. Exit zero and14876 assertions are caller receipts for finite evidence.

Full final correction verification:

> Focused recheck passed. D1 is resolved by restoring m>=T and1/p<delta for positivity at all three returns. I2 is implemented by separating arc disjointness,5h<3h_next, from containment,5*13<p. No remaining defects in the reviewed append.
>
> The v2 hashes are unchanged, so I1 remains resolved. Q1 remains open and nonblocking for this diagnostic. No cofactor-spacing or visitation result is claimed. I did not rerun the checker or builds.

## Sol actual-return spacing and block checkpoint — 2026-11-28 UTC

Independent fresh Sol/Medium reviewer `/root/spacing_checkpoint_review`
assessed `/tmp/pi-m4-actual-return-spacing.fPNmtn/report.md`, hash
`2bd4f5b63da3a0c7fd43ad16660a969d14f7963d04e22c360c9f10adcda7b02d`,
checker `4ba0c852d901b322eafa39d369347d9608bb26fdf70406a277d49738da1d388f`,
receipt `55ac69760de5a341e87b7e3031090931b0f108b8d722250c4a483d89a8fd72e1`,
and only the return-spacing owner append against preappend snapshot
`/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-sol-return-spacing-integration-neggzlu8/`.
It also reviewed the new first-block retrospective as a dated observational
checkpoint, then its23:27 resource-closeout paragraph. Parent captured replay
exited0 with101 checks and was byte-identical to the frozen receipt. Baseline
build/Test passed; no Lean changes. Fresh96% caller meter retains same account,
reset and credit balance,4points charged,1block/56trial reserved/unused.

Dispositions: no D. I1 self-contained cut-free decomposition applied and
rechecked. Q1 actual late placements or adequate spaced return sets remains
open. Retrospective claims no controlled model advantage or exhausted cap.
The one remaining point is reserved, not reported spent. Full returns follow
in plain mathematical notation.

> The exact screen and its production append are sound. At p=73, the first three anchors are all the quiet returns. Their maximum cofactor gap exceeds6759/10000>1/2, refuting the stated uniform-from-73 claim. The known shift4/73 also leaves all three phases outside(2/5,9/10). Neither fact refutes an unspecified eventual law or V.
>
> The covering criterion correctly uses a strict inequality. At equality an open arc can occupy the entire gap while excluding both endpoints. The resulting N>1/w bound concerns coverage under every translation, not a hit under the fixed actual shift.
>
> The retrospective is a dated observational checkpoint. The twelve completed screens match local commit history and review entries. Its97% caller reading is consistent with three measured points charged and two block points and57 trial points remaining. It distinguishes the prospective guard from exhaustion, and does not claim M4 acceptance or a measured model-quality advantage.
>
> - **Defects:** None found.
> - **I1, nonblocking:** Make the cut-free decomposition self-contained in `report.md:18–24` or the owner append. For0<=i<=n<4m, all denominators are below4p, and p,2p,3p have residues1,2,3 mod8. The only divisible denominator is8i+1=p at i=m. Thus the cofactor is p-integral independently of the cut used in the preceding owner section.
> - **Q1, nonblocking:** Actual late placement remains open. The next candidate must produce a hit for the known shift, or prove sufficient circular spacing for arbitrary target width at arbitrarily late anchors. A return-count bound alone settles neither.
>
> I read both adversarial guides, `AGENTS.md`, and the replacement procedure in full. I verified the three supplied packet hashes, inspected the exact owner append against its preappend copy at baseline `f9bf98e`, and reviewed retrospective hash `c0175043…`. I inspected the checker, frozen output, Lean interface, and relevant budget and review records. The101-check replay, build and Test results, live publication verification, and23:25:24 meter reading are caller evidence, not independent executions. I made no edits or mutations and ran no probes or builds.

Full focused correction/resource return:

> Focused recheck passed. I1 is resolved. The owner append now identifies the unique p-pole and establishes that C_n is p-integral without a cut or avoidance hypothesis. The mathematical claim is unchanged.
>
> The23:27 resource paragraph agrees with the handoff and caller receipt. A reading of96% against the original100% baseline charges four measured points, leaving one first-block point and56 trial points. The paragraph distinguishes the reserved point from measured spend, the earlier active snapshot from closeout, and the guard from exhaustion.
>
> **Defects:** None. **New improvements or questions:** None. Q1 remains open and nonblocking. V/M4 remain incomplete.
>
> I inspected the changed paragraphs and handoff read-only. Reviewed hashes were `a206f3f2…` for the owner document and `76223036…` for the retrospective. I did not rerun the meter, checker, or builds.


## Quiet-return local lifts — 2026-11-28 UTC

Fresh independent Sol/Medium reviewer `/root/return_lifts_review` assessed
baseline41be5aeab8bc0c5862e47f77a61b6a1c21ca54aa, the exact production append
in `/tmp/pi-m4-actual-return-lifts.XiSjbDp6/production.patch`, hash
72a6ba75ce1b3bf1664e3f1f4c87bd4ae40d60fcf68d0c65936b2d12183ca100,
and that directory's report/checker/receipt hashes recorded in the owner.
The sole owner append is [quiet-return local digits](../m4-language-auxiliaries.md#quiet-return-local-digits-still-leave-many-real-lifts).
Both full adversarial guides were read: Lean guide hash
798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c,
strategy/tooling guide hash
c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b.
Parent unchanged-copy replay exited0,7368 assertions, byte-identical stdout.
Process baseline38 tests and documentation94 tracked files passed with
UV_CACHE_DIR=/tmp/pi-m4-sol2-uv-cache; default cache was denied, no permissions
changed. No Lean change; pinned build/Test from first block remain applicable.

Whole cycle: no D. I1 explicit interior-interval convention and direct
reduced-denominator proof link implemented; I2 six small-edit fixture vectors
identified as exact-multiplier cases rather than sufficient j>=H+1 cases.
Both rechecked. Q1 actual lift placement remains unresolved and blocks V/M4,
not acceptance of this diagnostic. Full returned review follows.

> **Verdict.** The exact append establishes the paper-level quiet-return cofactor identities and a quantitative ambiguity result for one-edit comparisons, conditional on the existing reduced-denominator asymptotic. The elementary prime argument supplies arbitrarily late anchors with many return indices. It supplies no placement of the actual BBP orbit, and neither V nor M4 is closed.
>
> **Defects.** None. The synchronized integer correction has the stated binomial truncation because the omitted terms have valuation at least s. For the count, B>=p+1 makes the inverse-branch choice uniform in the targets and number of returns, and the total contraction depends only on the final lag. The floor condition selects the branch of S_m, not C_m. Inclusion–exclusion loses only subexponential factors on the p^s-spaced numerator grid and preserves the exact entry denominator. The narrow entry interval in the small-edit variant works because its width times the first multiplier is at least p^(-H)*B^(H+1). In the prime argument, after excluding finitely many primes, evaluation at a root of the primitive element’s minimal polynomial preserves the inverse identities for every zeta^j-1. This preserves exact order8h and gives d dividing m/h. These quantifiers give arbitrarily many returns at arbitrarily late anchors, not a rate of growth at all primes.
>
> **Nonblocking improvements.**
>
> - **I1 — Target domains, production lines1996–1999.** Carry over the packet’s explicit convention that the prescribed arcs are ordinary open intervals inside(0,1). An endpoint-touching or wrapping target should first be shrunk to such an interval. This makes the width budget used by the inverse-branch proof unambiguous.
> - **I2 — Small-edit fixture coverage, production lines2036–2040 and2068–2070; check.py lines176–184.** The six small-edit vectors verify the exact inverse-branch test, but none instantiates the sufficient asymptotic hypothesis j>=H+1. The first labels are2 at H=5 and1 at H=8. Distinguish these finite cases in the evidence note. This is not a gap in the analytic proof and does not require a new fixture.
>
> **Open questions.**
>
> - **Q1 — Actual lift placement, production lines2055–2062 and packet report lines203–232.** The first unsupported implication is from the available local data or exact reconstruction to an archimedean inequality for the actual lift. The smallest useful next test is to take one initialized endpoint identity and ask what explicit carry inequality would put an actual return in a fixed interior subarc after an arbitrary threshold. A uniqueness statement or more comparison vectors would not settle that test. This blocks V/M4, not acceptance of this screen.
>
> **Coverage and limits.** Read AGENTS.md, the reviewer-replacement and disposition procedures, and both full adversarial guides. Confirmed baseline41be5aeab8bc0c5862e47f77a61b6a1c21ca54aa and the supplied hashes. Inspected the exact append, report, checker, receipt, dependency statements, and checked orbit-index bridge. The7,368 assertions, documentation/process checks, and diff check are caller evidence. I did not execute them, run Lean, or independently reprove the existing source results. No Lean change is in scope.

Single focused correction recheck:

> Focused recheck complete. I1 and I2 are resolved. The appendix now specifies ordinary open intervals strictly inside(0,1), tells readers to shrink endpoint-touching or wrapping targets first, and links directly to the reduced-denominator proof. It also correctly distinguishes the six exact small-edit fixtures from the sufficient j>=H+1 regime.
>
> No new defects, improvements, or questions. Q1, placement of the actual lift after arbitrary thresholds, remains open and blocks V/M4, not this screen. I inspected the revised appendix read-only and ran no checks or probes.


## Alternative nearest-loss packing — 2026-11-29 UTC

Fresh independent Sol/Medium reviewer `/root/nearest_packing_review` read
baselineffb21641269cc939f27d0e9d5268d05deb825bcf and exact append in
`/tmp/pi-m4-nearest-loss-packing.H3DBdSHi/production.patch`, hash
8fffb190f0bc9d92307f0dd698361f57f01062d09ece5eeea0ada3cc3564aa48,
and the immutable report/checker/receipt hashes in the
[owner](../m4-crt-phase.md#alternative-nearest-erasures-have-small-common-losses).
It read both full adversarial guides with the hashes in the immediately
preceding review. Parent replay exited0,1663 exact assertions, byte-identical
stdout; diff check passed. Prior38process tests/docs94 passed; no Lean change.

No D. I1 common-history initialization, full span and global envelope clarified.
One focused recheck requested explicit m-1<=b<end<=M; parent implemented that
literal bound and the equivalent immediate-before-first/last-candidate wording,
matching the frozen report. This last literal clarification is parent-checked,
not represented as a separate reviewer execution. Q1 actual same-error mass
remains unresolved, blocks the proposed fixed-path consumer, not this result.
The full initial and focused returns follow in plain mathematical notation.

> **Verdict.** The scoped paper result is sound. For fixed r and c<6/log16, choosing a fixed k with the stated strict inequality lets one select r slots whose prescribed nearest edits have vanishing raw displacement through lag floor(c*m'). Cut-floor agreement at that scale remains conditional on the actual gap. The result does not control an externally fixed nearest-edit list or prove an actual visit.
>
> **Defects.** None.
>
> **Nonblocking improvements.**
>
> - **I1 — Make the uniformity hypotheses explicit in the production summary.** At docs/m4-crt-phase.md:1037–1069, “already-edited” means a history obtained from actual initialization by earlier grids inside the original O(log m) cluster, and the O(log m) bound must control L=end-b, not just the distances between candidate slots. The packet states both conditions. Briefly restate them and name the original envelope at its use. This is a documentation clarification, not a change to the result. The smallest check is to trace each ordinary step and grid denominator into that envelope.
>
> **Open questions.**
>
> - **Q1 — Same-error mass on a prescribed path.** At docs/m4-crt-phase.md:1100–1123, the first-edit congruence is valid because p is a unit modulo q and (Q/q)*(qU)=K in the localization. The principal-part residue alone does not bound the mass of primes satisfying this equation with the same centered e and their actual complements Q/q. For r=2, the smallest decisive mathematical test is to bound that mass below the chosen early-split threshold with a strict linear margin. A matching mass would leave a split possible but would not establish one. This remains open and does not block acceptance of the slot-selection result.
>
> **Coverage and evidence.** I confirmed baselineffb21641269cc939f27d0e9d5268d05deb825bcf and all six supplied hashes, read AGENTS.md, the replacement/disposition procedure, both adversarial guides in full, the packet, and the exact production append with its relevant background. I independently reconstructed the divisibility: the backward forcing sum is cleared by F, oddness removes the power of16, and hence E divides Q_i*F. Each scaled grid numerator is a multiple of its own G_i, while the difference cannot vanish because the later edit retains its fresh denominator prime. The resulting bound is independent of prior allowed choices. Applying packing to a fixed subset proves the sparsity threshold. The fixed-size PNT grouping, strict shadow exponent, and necessary split inequality all preserve the stated quantifier order. The final gcd loss does not enter the magnitude of its own edit.
>
> The1,663 assertions and byte-identical replay, prior test results, and clean diff check are caller evidence. I did not execute them or run builds or probes. This is a read-only paper review, not Lean verification or M4 acceptance.

Focused progress return:

> Focused recheck: edits specify initialized grid history, L and global envelope as requested. Tiny remaining I1 quantifier ambiguity: b before any candidate in the next group plus end-b=O(log m) technically lets actual b<m-1, while E dividing lcm(denS_(m-1),denA(m)..denA(M)) uses m-1<=b<=end<=M. The actual construction already has this. Add b immediately before the first candidate of the group, and end at the last candidate (as frozen report defines b), or explicitly delimit m-1<=b<end<=M. No defect in the scoped theorem, no new D/I/Q, prior Q1 unchanged.

Focused final return:

> **I1 is nearly resolved.** The revision states how the edited history starts, bounds the full span L=end-b, and names the global envelope. To make the envelope divisibility explicit, also require m-1<=b<end<=M, or take b immediately before the group’s first candidate and end at its last candidate. The selected construction already satisfies those bounds, so this does not change the result.
>
> No new defects, improvements, or open questions. Q1 remains open and does not block the slot-selection result. I inspected the production diff read-only under both previously read guides and ran no replay or build.


## Actual rarity and Gaussian phase freedom — 2026-11-29 UTC

Discovery worker `/root/actual_loss_rigidity_astra`, Astra/Medium, delivered
immutable `/tmp/pi-m4-actual-loss-rigidity.10lavGFF/`; owner records all three
packet hashes. Independent fresh Sol/Medium reviewer `/root/actual_rarity_phase_review`
assessed baseline daf0e6f92e85f35a846b9505ad195311eaeb2bbb and exact append
`production.patch`, hash
f97efdd50085563941b6135609d6e0b03c5fa8c3bb9f0e7aeac300dc24537280,
to [actual rarity and finite phase freedom](../m4-crt-phase.md#actual-large-nearest-losses-are-rare-but-do-not-select-a-real-phase).
Both full adversarial guides were read; hashes remain the same as the
preceding two reviews. Parent replay553 assertions exited0, byte-identical.
Docs94 and diff checks passed. No Lean change; small fixtures do not
instantiate asymptotic dyadic transfer or independently evaluate quadrature.

Whole cycle no D. I1 implemented: the owner now proves rarity using only
ambient lcm/Chebyshev with absolute C_0, removing need for the sharper
PNT-dependent actual denominator asymptotic. Prime supply in the separate
steering construction still uses fixed-progression PNT. I2 exact signed
shadow identity, fixed-target endpoint margins and uniformity over chosen
admissible j, and single-prime lower ratio clarified. Both rechecked.
Q1 actual-scale polynomial-height joint steering is unresolved and becomes
the next bounded test; it does not block this checkpoint. Full returns follow.

> **Verdict.** No blocking defect. The append establishes O_epsilon(1) heavy actual first-nearest losses per dyadic shell and two possible outcomes for a single edited finite window. The edit preserves the reduced denominators, centered errors and protected losses as claimed. Neither result selects the actual phase or advances V to acceptance.
>
> **Defects.** None. The interval-lcm divisibility follows level by level from the binomial valuation. The overlap is nonzero because the later fresh prime survives in its nearest error and cannot divide an earlier error denominator. The quiet band contains just the first pole through the window, and Euler’s criterion gives the stated principal coefficient in both residue classes. Outside P, each shift of x_n is divisible by the full corresponding prime power of D_n. At primes in P, the forbidden classes remove exactly those primes from the new gcd. The CRT interval count pays for every forbidden-class selection and still has a main term dominating its error. Finally, the homogeneous edit cancels out of both signed comparisons. The index is2N+j+1, and the recurrence comparison uses only admissible j.
>
> **Nonblocking improvements.**
>
> - **I1 — docs/m4-crt-phase.md:1168–1179.** Clarify that the displayed coefficient12 uses the existing PNT-dependent denominator asymptotic, but rarity itself does not need PNT. The same Chebyshev bound gives log Q_b<=log lcm(1,...,8b+6)=O(X). Replace12 by an absolute constant and choose k*epsilon above it. This is a paper check and does not change the result.
> - **I2 — docs/m4-crt-phase.md:1231–1259.** State the exact perturbed shadow identity from the report and quantify the hit for each fixed0<=a<b<=1, uniformly over the chosen admissible j=j(N) once N is large enough. A middle-third predictor arc leaves a fixed margin even when a=0 or b=1. For the single-prime variant, say the main/error ratio is at least of order log N, since the proof only bounds the forbidden-list size above. These clarifications require no new computation.
>
> **Open questions.**
>
> - **Q1 — docs/m4-crt-phase.md:1268–1272.** Actual-scale, polynomial-height steering remains unproved and does not block this checkpoint. The smallest next test is a lower bound for the joint count with abs(a)<=C*P/N^2, the same forbidden residues, and the actual multiplier16^N mod P landing in the admissible avoiding set. A positive count would strengthen the comparison obstruction. A negative result would not supply an actual hit.
>
> I matched the supplied hashes and inspected the exact append at daf0e6f92e85f35a846b9505ad195311eaeb2bbb, both full adversarial guides, the replacement/disposition procedure, the packet, and the relevant Gaussian and Lean interfaces. I did not run the checker, builds or probes. The553-assertion replay and other passing checks are caller receipts. The checker uses true S_(2N) with the signed bound, not independent quadrature, and its s=5,J=2 fixtures do not instantiate the admissible transfer or any asymptotic claim.

Single focused follow-up:

> I1 and I2 are resolved. The rarity proof now uses only the elementary ambient-lcm bound and Chebyshev’s estimate. The phase argument states the exact signed shadow identity for admissible shifts, gives a uniform fixed-target margin including endpoints, and correctly bounds the single-prime sieve ratio from below.
>
> No new defects, improvements, or questions. Q1 remains open and nonblocking for this checkpoint. Read-only recheck of the revised paragraphs only.


## Forcing-scale steering and raw-pole boundary — 2026-11-29 UTC

Fresh independent Sol/Medium reviewer `/root/forcing_scale_raw_review` assessed
baseline0b9548eb02d55fc311de49ea063651faa49a3729, immutable packet
`/tmp/pi-m4-forcing-scale.HnXLAXqN/` hashes recorded in the owner, and exact
production append `production.patch`, hash
42df0a6189ed0d74af874e94beaaf2ef7029da7f8a2fae0cbf0f053308bdea68,
to [forcing-scale steering and raw poles](../m4-fourier-windows.md#forcing-sized-steering-has-a-height-cost-and-a-raw-pole-boundary).
Both full adversarial guides read, unchanged hashes as preceding reviews.
Parent replay1072 assertions exit0, byte-identical; diff check passed.
Process38tests/docs94 baseline pass, no Lean changes. Large modular fixtures
compute no huge prefix; small fixtures are not asymptotic admissible transfers
and do not independently evaluate Gaussian quadrature.

No D. I1 upper-bound wording implemented/rechecked. Its alternative a=0modq
exclusion to force a deliberately large-denominator witness was declined as
unnecessary: the result needs an upper height bound and makes no actual-phase
polynomial-height impossibility claim. Reconsider only if that separate lower
witness claim is needed. I2 termwise-resonance qualifier implemented/rechecked.
Q1 actual adjacent aggregate plus older-prefix consumer remains unresolved;
next worker investigates it. Full returned review and focused follow-up follow.

> Verdict: The scoped paper argument supports forcing-sized finite-window steering, a matching-order generic height obstruction, and the aligned raw-pole estimates. It does not place the actual prefix or establish V/M4.
>
> **Defects:** None in the scoped mathematical claims.
>
> **Nonblocking improvements**
>
> - **I1 — Height wording, docs/m4-fourier-windows.md:3022–23.** Replace loses polynomial height with does not guarantee polynomial height. The argument bounds the height from above, and an unspecified surviving numerator can share factors with P. The generic lower bound cannot fill this gap for the actual phase. To obtain a deliberately superpolynomial witness instead, exclude a=0 mod q for each selected q. This adds one forbidden class per prime without changing the count’s asymptotics. Since the original forcing denominator is coprime to P, the reduced edited denominator then contains P. This is an untested paper repair, not a required change to the core result.
> - **I2 — Resonance scope, docs/m4-fourier-windows.md:3095.** Say blanket termwise nearby-suffix smallness. A single positive quarter resonance rules out uniform single-term negligibility, not cancellation in a block. The following sentence already preserves that distinction.
>
> **Open questions**
>
> - **Q1 — Actual aggregate and prefix, docs/m4-fourier-windows.md:3098–3104.** Sum the explicit dyadic numerators over a specified adjacent block modulo2^max(w), retaining the old-prefix term and the signed residual. This can test whether the quarter persists in that block, but even persistence does not place the initialized phase. The moving-site limiting affine map is conjugate to x->16x and cannot supply that placement on its own. Open for V/M4, nonblocking for this checkpoint.
>
> I independently checked the exact append and packet hashes against baseline0b9548eb02d55fc311de49ea063651faa49a3729, read both full adversarial guides and the repository’s replacement-review and disposition rules, and reconstructed the quiet-band and fresh-at-L arguments, the signed CRT preimage count, the Gaussian/shadow transfer at recurrence index M+j+1, the digit-cylinder bound, and the modular and dyadic residue identities. I inspected the checker and receipt but did not run them. The caller’s1,072 assertions cover finite diagnostics only. The small edits are not asymptotically admissible fixtures, the large fixtures evaluate no BBP prefix, and neither independently checks quadrature or the PNT input.

Single focused follow-up:

> Focused follow-up complete on the two supplied replacement sentences.
>
> - **I1 resolved.** The revised text states a height upper bound without claiming a polynomial-height guarantee or a superpolynomial lower bound for an actual-phase witness. No new residue exclusion is needed.
> - **I2 resolved.** Termwise limits the quarter-resonance conclusion to single-term negligibility and leaves block cancellation open.
>
> No new defects, improvements, or questions. Q1 remains open for V/M4 and nonblocking for this checkpoint. I reviewed only the supplied replacement text and ran no commands or checks.


## Actual suffix signs and common-output prefix grid — 2026-11-29 UTC

Discovery worker actual_suffix_aggregate_astra, Astra/Medium, supplied the
immutable `/tmp/pi-m4-suffix-moments.mhstAjiJ/` report/checker/receipt with
hashes in the owner. Fresh independent Sol/Medium reviewer
`/root/suffix_grid_review` assessed baseline8a5d4bbbfc74be063193c38b83b8ce791851a550
and exact owner append `production.patch`, hash
afa57bbd716f90e18d3493601e1f3fd6c75888f7a456b08e75f19649a2238e4d,
to [actual suffix/grid](../m4-fourier-windows.md#actual-suffix-cancellation-and-joint-grids-of-older-prefixes).
Both full guides read, unchanged hashes as preceding reviews. Parent exact
replay1308 assertions exited0, stdout byte-identical. No initialized prefix
or pi-digit census; large tests use modular coefficients. Prior38process/docs94
checks passed; no Lean change. New results are reviewed paper mathematics.

No D. I1 explicit t>=1,d>=4t,1<=D_ell<=M/2 and odd d implemented/rechecked,
with eventual validity for fixed t and chosen growing Q. Q1 actual canonical
comparison signs are unresolved; no grid or finite fixture supplies them.
It blocks V/M4, not this scoped result. Full returns follow.

Initial progress return:

> Initial review complete. D: none. I1 nonblocking (docs/m4-fourier-windows.md ~3184–3209): state t>=1,d>=4t,1<=D_ell<=M/2 and d odd where integral clearing/lifting are invoked; explicitly note fixed t and the chosen growing Q ensure them eventually. Q1 (~3222–3232) only blocks V/M4: an A-specific estimate must put the positive canonical comparison into index arcs whose delta_s enlargement (and subsequent T_(M+j) displacement) stays inside the target, for some admissible j along unbounded anchors. A finite numerator census or repeat coefficient-grid checker cannot establish this. Independently read exact hunk and verified hashes of patch, report, checker, receipt and both complete guides; read AGENTS and procedure replacement/dispositions and traced Lean inputs by read-only source inspection. Analytically confirmed signs, integer clearing, uniform half/boundary/superlinear/growing exponents, mod-256 P_7(1)=159 via handwritten triangular recurrence, dyadic lifting, Fourier restoration and cyclic +1 lift. No replay/build/probe. Caller’s1308-assertion evidence has no actual initialized prefix or pi-digit census; new statements remain paper-level. Focused follow-up available.

Final return:

> The signed half-block cancellation, opposite-sided bracket, and growing grid at a common output are sound as paper arguments. The grid is not a set of recurrence visits. Restoring each matching tail makes every corrected phase identical, so the unweighted Fourier cancellation does not transfer.
>
> **Defects:** None found.
>
> **I1 — Nonblocking, docs/m4-fourier-windows.md lines3184–3209.** State t>=1,d>=4t,1<=D_ell<=M/2, and odd d where clearing and lifting are used. Fixed t and the proposed growing Q both satisfy these conditions eventually. This makes the compressed argument directly checkable against the endpoint bound.
>
> **Q1 — Open, lines3222–3232.** An actual-prefix estimate must locate the unique positive canonical comparison in an arc that stays inside a prescribed target after grid error and the late-tail displacement, for some admissible j along unbounded anchors. This blocks V/M4, not the scoped paper results. More coefficient-grid fixtures cannot discharge it.
>
> I read both full adversarial guides and the replacement and disposition procedure, verified the exact hunk and packet hashes, and independently checked the mathematics and Lean input statements by read-only inspection. I did not run builds, probes, or the checker. The caller’s1,308 assertions are finite fixture evidence and sample no initialized prefix phases or pi digits.

Single focused follow-up:

> I1 resolved. The only change to the reviewed hunk makes the clearing and lifting hypotheses explicit. They hold eventually for both fixed t and the growing Q: the smallest cutoff is(t+1)*d-v-t>0, the largest is polynomial in s and hence below M/2, and t=O(log s) gives d>=4t. Even s makes d odd.
>
> No new D/I/Q items. Q1 remains open and blocks V/M4, not this paper result. This was a read-only text comparison and mathematical recheck. No builds, probes, or checker runs.


## Signed near-return hierarchy — 2026-11-29 UTC

Astra/Medium worker canonical_sign_discovery_astra supplied immutable
`/tmp/pi-m4-cubic-collisions.0uNjGdRb/`, with hashes in the owner.
Fresh independent Sol/Medium `/root/signed_pair_review` assessed baseline
3e7ce317bc7c20fc1b3529bcfe9453d8d8dc5f78 and exact appendix
`production.patch`, hash
bb4d816c4997fc5ab8a5fed8384ba246eca3513bd2740bebe40f9c1dace234d5,
to [signed near-return hierarchy](../m4-crt-phase.md#actual-tail-coefficients-define-a-signed-near-return-hierarchy).
Both full adversarial guides read, hashes unchanged as preceding reviews.
Parent replay exit0, byte-identical: jets/gauge cases and120 rigorous tail
enclosures, no pi digits or initialized-phase census. Diff check passed.
Separate pending shifted-moment Lean code was expressly excluded from this
paper review. The paper does not claim kernel-checked pair-count results.

No D. I1 counted event/all-order nonzero moments and I2 guaranteed lower
separation, not an attained distance, implemented/rechecked. The immediate
1/N-to-3/N true-count sandwich and compact Cauchy count were also rechecked.
Q1 actual small-canonical-numerator upper count remains unresolved and blocks
use for V, not this diagnostic. Different fixed orders use the same output
pairs and supply no independent averaging. Full returned reviews follow.

Initial progress:

> Paper review: no blocking defects found. I1(current scope, nonblocking) at m4-crt-phase1302–1318,1334–1340: production excerpt omits explicit nonvanishing of all a_r used for uniform comparability and does not name Z_r as distance operand. State moment formula a_r=(-1)^(r-2)*(r-1)*integral u^(r-2)dmu with positive mass at u>0(known representation), and dist(Z_r,Z integers)<=2/N. A compact count identity floor(N/H)*(H^2/K-H)/2-Nl much larger than_w N^(2-d)/(ln N)^2 follows since d<1; optional clarification. Q1 actual pair upper bound open, nonblocking paper and blocking use to prove V. Full review follows.

Final:

> **Verdict.** No blocking defects in the signed near-return paper argument at baseline3e7ce317. A permanent hole forces the stated lower bound at every fixed order. The denominator calculation excludes exact coincidences, and the rational-period models verify the intended discrimination and its limits. None of these results supplies an actual pair-count upper bound or proves V/M4.
>
> **Defects.** None.
>
> **Improvements.**
>
> - **I1 — Make the counted event and the all-order sign explicit.** At docs/m4-crt-phase.md:1302–1318, write dist(Z_r(n,h),Z integers)<=2/N and include a_r=(-1)^(r-2)*(r-1)*integral u^(r-2)dmu. The existing measure has mass1/64, support in[9/8,infinity), and finite moments, so this justifies the nonzero center at every fixed order, not only the three tested orders. Nonblocking. A focused reread of the definition and the two mean-value estimates suffices.
> - **I2 — Describe the denominator separation as a guarantee, not a measured distance.** At docs/m4-crt-phase.md:1355–1358, state that a nonintegral Z_r has distance at least1/den(Z_r)=exp(-6k+o_r(N)). The denominator alone does not establish that any pair reaches that scale. Nonblocking. The reduced-fraction inequality verifies the wording directly.
>
> **Open questions.**
>
> - **Q1 — Actual upper count.** At docs/m4-crt-phase.md:1340–1344,1383–1386, the missing result is a bound on how often the actual centered numerator nu satisfies N*abs(nu)<=2q, with q=den(Z_r), in the stated output and lag windows. A decisive next check would be one fixed-order, unbounded-block estimate beating the lower bound for one specified word length. As a diagnostic, the uniform derivative error sandwiches the rational test between true-phase return counts at widths1/N and3/N; different orders do not provide independent samples. Open and blocking any use of this route to prove V, but not acceptance of the paper checkpoint.
>
> **Coverage.** I read AGENTS.md, the replacement and disposition procedure, both full adversarial guides, and the four exact packet files, and independently matched the supplied hashes. The checks were read-only. On the mathematics, the pair-count subtraction costs at most Nl, negligible against NH/N^d since d<1. For fixed r, the derivative bound is uniform because k>=N/2 eventually and H=o(N). The denominator comparison works in both directions with logarithmic loss O_r(h log N+log N)=o(N). For the models, a fixed rational period has a fixed nonzero gap away from integral differences, while the first mismatch supplies a signed drift larger than2/N and tending to zero. The gauge is positive completely monotone because each signed derivative of U is positive and decreasing. Its endpoint term preserves exponent8, and order3 modulo21 gives the cubic count NH/3 asymptotically. I inspected the checker and receipt but did not execute them. The byte-identical replay and diff check are caller evidence, and the separate Lean changes were excluded.

Focused return:

> Focused read-only recheck complete. I1 and I2 are resolved. The revised section gives the moment formula and nonvanishing for every fixed order, explicitly counts the distance of Z_r to the integers, and correctly states1/den(Z_r) as a lower bound without claiming it is attained.
>
> The new count comparison is valid on the same output and lag windows. Distance to the integers is1-Lipschitz, and the uniform error is eventually at most1/N for each fixed order. Thus the true-phase count at width1/N is at most C_r(N), which is at most the true-phase count at width3/N. The compact Cauchy–Schwarz count also has the stated order because d<1.
>
> No new defects, improvements, or questions. Q1 remains open. The comparison does not supply an actual upper bound or independent samples. It does not block this paper checkpoint, and V/M4 remain open. No checker, build, or probe was run.


## Shifted raw moments: kernel implementation — 2026-11-29 UTC

Fresh independent Sol/Medium `/root/shifted_moments_lean_review` assessed
baseline3e7ce317bc7c20fc1b3529bcfe9453d8d8dc5f78 and the four-file code
patch in
`/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-shifted-moment-review-2klrz_9q/code.patch`,
hash c04270a306a4310b4f80e72f95c09b8fc5b8e9159f32ed5efe1d7d208d0b4f58.
Its manifest records root export, TailAsymptotics helper, new ShiftedTailMoments
and Test hashes. Both full adversarial guides were read, with unchanged
hashes from the preceding reviews. No unrelated staged/user changes in scope.

Caller evidence: pinned Lean4.37.0-rc1; full lake build7257jobs exit0;
lake env lean Test.lean exit0 including all eight new exact standard-axiom
guards; root probe verifies all-integer shifts, raw expanded HasSum and
D=-1 coefficient -39. The only permitted dependencies printed were
propext,Classical.choice,Quot.sound. No new dependency/pin or trust shortcut.
Early compiler failures were controlled rewriting/finite-sum/eta-expansion
repairs, not missing mathematics; all final probes passed.

No D. I1 odd-order expanded source audit implemented, Test rerun exit0,
and independently rechecked in the single focused follow-up. No blocking Q.
The downstream shifted-tail finite expansion, explicit remainder/sign and
grid bounds remain paper-level, and actual placement remains open. This
prerequisite is accepted; V/M4 are not. Full returned review follows.

> **Verdict:** The four-file patch proves the intended shifted raw-moment prerequisite for every natural order k and every signed integer D, with no additional mathematical hypotheses. It does not prove the finite shifted-tail expansion, its remainder estimate, the signed bracket, the grid, or universal visitation.
>
> ShiftedTailMoments.lean:16–22 uses8r+(9,12,13,14)=8(r+1)+(1,4,5,6), the actual weights4,-2,-1,-1, and the factor16^(-r-1). The power is(8D-u)^k, with D cast directly from Z. The pointwise binomial identity therefore contributes(-1)^i on the unshifted moment of order i. The HasSum proof combines only finitely many existing summable series, and the integrality witness is the corresponding finite sum in Z. Independently, the weighted constant, linear, and quadratic pole sums give raw moments0,-1,-23. Translation gives0,1,16D-23, including-39 at D=-1.
>
> **Defects:** None.
>
> **Nonblocking improvements:** **I1** — Test.lean:2412–2423 checks the expanded four-pole HasSum at order two. An unconditional reversal of the power base is invisible in this particular fixture because the order is even. Add an expanded first-order fixture or generalize the expanded HasSum audit over k to make the direct source-form check sensitive to odd-order sign. This is optional current-scope hardening, not a correctness gap in the already-reviewed binomial proof. Proposed check is unrun.
>
> **Open questions or missing evidence:** None that block this prerequisite. The first downstream step not established by this patch is the finite expansion of the actual bbpTail(M-D) with an explicit remainder, corresponding to(SE) in docs/m4-fourier-windows.md:3128–3136.
>
> **Coverage and limits:** Read AGENTS.md, the replacement and disposition procedure, and both adversarial guides in full, with guide hashes matching the request. Verified the exact patch hash, all four manifest file hashes, and scoped comparison with baseline3e7ce317. Inspected the root export, the existing raw-moment dependencies, both toolchain pins, and the eight guarded axiom audits. Build, audit, and root-probe success are caller receipts. I performed no builds, probes, edits, Git mutations, or service calls.

Focused follow-up, including the new blueprint row and owner status paragraph:

> **I1 resolved.** Test.lean:2425–2437 consumes the exported first-order HasSum theorem and checks its summand against the explicit four-pole expression. Reversing the power base changes the first-order numerator from15 to-15, so this fixture catches the sign error that the even-order fixture cannot.
>
> The new blueprint row and Fourier paragraph accurately record the convergent, integral shifted moments and their binomial formula for every natural order and signed integer shift. They do not claim the shifted-tail expansion, remainder estimate, bracket, grid, or universal visitation. The review status can now be marked complete.
>
> **Defects:** None. **New improvements:** None. **Open questions:** None blocking this prerequisite.
>
> Verified the new Test.lean hash and the three unchanged Lean source hashes. Applied the same two adversarial guides. Build and test results are caller receipts and were not rerun.


## Initialized diagonal and full-window cofactor obstruction — 2026-11-29 UTC

Independent Sol/Medium `/root/diagonal_cofactor_review` reviewed the exact
CRT appendix at baseline9d64eb156e5a0cf798f9afacd7c864ceb87c3c1f,
initial production patch362f2b163b14180b304e30532317aa55f6084ad849abd860c88990560a6bfffa,
in `/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-diagonal-integration-io8m4t8i/`.
The immutable packet is `/tmp/pi-m4-diagonal-cofactor.2UUTuQzs/`:
report55ab5cb31e73d524e4eba63570bf7aa388793b078b863a2f2a66ed2aa7b3a19b,
checkerb8ebcf42fd255c6839a80d3fd88a56bb0b512c1d6163d1a6356b8564aa7c90af,
receiptacb6697a88fc199b805e1e5760d8bf1acc66659e93af3c349648c5f4fd4777a8.
Both full adversarial guides and replacement procedure were read. No unrelated
work, pending Frobenius material or shifted-expansion Lean code was in scope.
Parent replay exit0 byte-identical: N8192,2399 moving primes,190 pure primes,
raw denominator/localization, terminal and cubic checks,27 restored characters.
No actual word/pair-success census. These are caller receipts, not reviewer runs.

No D. I1 tracked forbidden-class/terminal-error derivation and I2 entropy
transfer/strength clarified and independently rechecked. Q1 initialized
nonexceptionality remains open, blocking V/M4 but not this paper checkpoint.
Full returned final review and focused return follow.

> The checkpoint is mathematically sound at its stated scope. For every sufficiently large N, an N-dependent change of entry preserves the exact forcing, every reduced denominator in the window, and all prime components outside Q, while making every admissible cubic pair pass. This refutes an entry-uniform inference from those data. It does not decide the initialized count or establish an infinite counterexample. The three-prime fiber estimate and the conditional entropy consequence also check out.
>
> **Defects:** None.
>
> **I1:** Lines1441–1470: keep the forbidden-class formula, shift bounds, and terminal-to-pair error in tracked text: b=p16^(K-k)S_k mod p, J=-(Q/p)b, pair error1/(5N)+(415/1024)16^D H/K^5. Direct check; no new census.
>
> **I2:** Lines1480–1495: specify ordinary word-collision transfer via the prior width1/N sandwich and four-bit codes of consecutive hexadecimal digits. Big-O already gives the limiting density restriction; little-o is needed for the hole comparison.
>
> **Q1:** Lines1473–1478,1497–1503: the initialized numerator is not shown nonexceptional. A focused next test is a two-scale signed cut using exact gap forcing and the zero-entry numerator; coprime band nonpasting is insufficient. This blocks V, not the paper.
>
> Reviewed the exact append at baseline9d64eb156e5a0cf798f9afacd7c864ceb87c3c1f, hash matched, both guides and replacement/disposition procedure. Fixed-N8192 replay and prior validations are caller evidence; no execution and no Lean claim.

Focused return:

> I1 and I2 are resolved on read-only recheck. The tracked proof now gives the forbidden residue class, shift bounds, and total cubic error. It also explains the collision transfer, four-bit coding, and distinction between the big-O entropy consequence and the little-o hole comparison.
>
> No new defects, improvements, or questions. Q1 remains open and still blocks V/M4, not this checkpoint. I inspected the revised text only and did not execute the checker or any validation.


## Shifted-tail expansion and absolute remainder — 2026-11-29 UTC

Independent Sol/Medium `/root/shifted_expansion_review` assessed exact
three-file code scope at baseline9d64eb156e5a0cf798f9afacd7c864ceb87c3c1f:
`/tmp/pi-m4-shifted-expansion-review/scope.txt`,
SHA256f0bfb3890215876f238fdaf388eb8a934da03a097af9c0b1b3ee993ef4301644.
New ShiftedTailExpansion source4dda43c59611a3e30a50b1a2e7b7d5dd62291c7122f3260a613314ae8d88cb5b;
root38abd448f893b7fdd219440b10ac23758f6065a93ac7439a551c741107faa974;
initialTesta31030d02ba16dffbe81edc1ccb4e8eb7421502024f18970a890a1730079dbbd.
Follow-up Test942f96fab82a91c085e18de62201dc8efccab2b4e4b0b2aafbbdd47126f6dbd4.
Routine new blueprint row/owner status paragraph were included in follow-up;
all unrelated work and pending Frobenius material excluded. Full build7259jobs,
Test and root physical-index/boundary probes exit0. Five guarded axioms are
propext,Classical.choice,Quot.sound only. Reviewer evidence was read-only.

I1 shift-dependent order-three audit applied and independently rechecked.
D1 documentation amplification ambiguity fixed to state abs(R)<=B and
abs(16^E*R)<=16^E*B; final wording recheck passed. Q1 signed endpoints,
admissible-scale decay and suffix consumers remain separate future work.
No visitation conclusion. Full returns follow.

Initial review:

> **Verdict.** No defects found in the scoped expansion. The code proves exact finite division of the actual BBP tail and convergence of its explicit four-pole remainder for0<N,D<=N. Under the stronger2D<=N, it proves the stated absolute bound and its16^E-scaled form. This matches the generic estimate(SE) in docs/m4-fourier-windows.md:3128–3136, not the subsequent signed endpoint, grid, or visitation claims.
>
> At ShiftedTailExpansion.lean:44–73, coefficient index N-D+r+1 gives offsets8r+9,8r+12,8r+13,8r+14 and weights4,-2,-1,-1. With X=8N and x=8D-a, the denominator is X-x=8(N-D)+a>0, including at D=N. The K=0 finite sum is empty and the remainder retains the entire tail. The summed equality uses convergence of both series, not a bare tsum identity(:79–97,:234–236). For the bound, X-x>=X/2, the absolute weights sum to8, and the outer16^(-r-1) cancels the factor2*8. The remaining geometric series sums to16/13<2(:130–247).
>
> **Defects.** None.
>
> **Nonblocking improvements.** I1 — Downstream root fixture(Test.lean:2496–2511). The existing tests check D=N,K=0, and a physical coefficient index at K=2. The K=2 correction only reaches degree one, whose moment is independent of D. A small consumer test could instantiate shiftedTail_expansion3 2 1 and specialize the correction to9/4096, obtaining bbpTail1=9/4096+shiftedTailRemainder3 2 1. This exercises the first shift-dependent moment and normalization through the root. The value follows from0/16+1/16^2-7/16^3. Suggested fixture, not run.
>
> **Open questions or missing evidence.** None blocking this checkpoint. Q1 — Later endpoint application(docs/m4-fourier-windows.md:3140–3150). The theorem supplies an upper bound, not decay for an arbitrary choice of K,E,D,N, and it does not retain a sign. The smallest next consumer is to instantiate both paper endpoint bounds with the actual order and amplification, prove the chosen scales make the bounds shrink, and keep sign and suffix assembly separate. This is outside the reviewed patch.
>
> **Evidence and limits.** I independently verified baseline9d64eb156e5a0cf798f9afacd7c864ceb87c3c1f, scope SHA256f0bfb3890215876f238fdaf388eb8a934da03a097af9c0b1b3ee993ef4301644, and exact correspondence of the reviewed new file, root import, and Test.lean append. I inspected the existing source definitions, reviewed the statements and proof dependencies, and ran the read-only diff whitespace check on the two tracked files. I saw no proof bypass, pin change, or external Lean dependency. lake build exit0(7259jobs), lake env lean Test.lean exit0, the root probe, and the five guarded axiom outputs were caller evidence. I did not run Lean or edit files.
>
> Read in full, with SHA256: AGENTS.md ddf33a295ac81de2a5890d41b0361f506f0d9a78413b6146e91b5740b5d0df49; docs/gemini-review.md fc8444a0233d2684f49d40e50686e9af0584968c8bc717e8df5cbe5bea6cdffb; docs/code-reviews/lean-adversarial-review-prompt.md798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c; docs/code-reviews/lean-proof-strategy-and-tooling-review.md c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b.

Focused follow-up:

> **Verdict.** I1 is resolved. The new fixture consumes shiftedTail_expansion3 2 1 through the library root and checks the first shift-dependent moment. The updated status notes preserve the open M4 obligations, but the blueprint needs one clarification about amplification.
>
> **Defects.** D1, low severity, documentation only. docs/proof-blueprint.md:95 gives the unscaled bound B and says “including forward amplification.” That can be read as abs(16^E R)<=B, whereas the theorem gives abs(16^E R)<=16^E B. At N=1,D=0,K=0, the remainder is the positive bbpTail1, so no bound independent of E works. State the two inequalities separately, retaining0<N and2D<=N. No Lean defect.
>
> **Improvements.** I1 implemented and rechecked at Test.lean:2513–2518. The fixture obtains9/4096 from0/16+1/16^2-7/16^3 and leaves the remainder visible. No new improvements.
>
> **Questions.** Q1 remains open for later M4 work and does not block this checkpoint. No new questions. The Fourier note accurately separates the generic expansion from signed endpoints, admissible-scale decay, suffix assembly, grid, and actual visits.
>
> **Coverage.** I reread both unchanged adversarial guides, checked the fixture and Test SHA256942f96fab82a91c085e18de62201dc8efccab2b4e4b0b2aafbbdd47126f6dbd4, confirmed the Lean source matches the original scope, and compared only the two documentation deltas from their supplied before copies. The intervening HEAD commit8dfc305 did not affect those files. lake env lean Test.lean exit0, session29643, was caller evidence. I ran no validation and made no changes.

Final wording recheck:

> D1 resolved. The blueprint now distinguishes abs(R)<=B from abs(16^E R)<=16^E B for every natural E. The Fourier note explicitly retains0<N and2D<=N for both bounds and distinguishes them from the equality hypothesis D<=N. Both match the Lean statements.
>
> No remaining or new defects, improvements, or blocking questions in this wording recheck. I1 remains resolved. Q1 remains open for later M4 work. I inspected only the repaired wording against the unchanged Lean statements and review guides. No validation was run and no files were changed.


## Shifted dyadic endpoint signs and decay — 2026-11-29 UTC

Independent Sol/Medium `/root/shifted_sign_shadow_review` reviewed exact
packet `/tmp/pi-m4-shifted-sign-shadow-review/scope.txt`,
SHA256b7eee46e3d881fd29d5fc094b236318305e222e7e3b7fd9c53f5549c013c1214,
baseline25a107fd454a3fe46d45e781db7d456fc1030a4e. Scope: new
ShiftedTailSigns/ShiftedTailShadow, two root imports, Test append, and new
blueprint row/owner status paragraph only. No unrelated work in scope.
Signs source99f95fdc72bb3fc5f41a6f62b4d982118ddf1503bf3d165b4e104dc62656c166;
Shadow sourcee8860875401a52e3a40ba3b479b40549063cf26e50b00675e09c6f24a168e6c7;
root06ddbccadf424528d8b0ee5712853b02e3d15fe69334f832569be117bb500b26;
initialTest8d49762bca3f672a18efeb86294782a1b087260c844b8c2e38c9797c0d211f5a.
Full pinned build7263jobs and initialTest exit0; six guarded axioms standard3.
Parent root probes exercise minimal negative anchor, positive equality bounds
and odd order. Worker scratch/probe commands also passed. These are caller
receipts, not reviewer execution. No new libraries/pins/trust shortcuts.

D1 missing N>0 in status summaries fixed. I1 odd-s exact-clearing endpoint
audit added, final caller Test and focused review passed. No Lean defect. No
blocking Q; suffix/grid/placement remain distinct downstream obligations.
Full returned initial review follows.

> The Lean changes establish the scoped endpoint component for the actual BBP tail, including odd s, with the stated explicit error bounds. I found one documentation defect and no Lean defect. The paper’s sharper rate, suffix assembly, joint grid, initialized placement, and V remain outside this result.
>
> **Defects**
>
> D1 — Missing positive-anchor premise in both status summaries. docs/proof-blueprint.md:96 and docs/m4-fourier-windows.md:3276 state the shift-one sign without N>0, which ShiftedTailSigns.lean:43–44,63–64 requires. For K=2,N=0, the denominator of each actual remainder term contains the zero factor(8N)^K. Real division by zero in Lean is zero, so each term and the total remainder are zero, not negative. Add N>0 to both summaries and compare the revised wording with the exact type at Test.lean:2554–2555. No Lean change is required.
>
> **Nonblocking improvements**
>
> I1 — Exercise odd-parity clearing at equality. Test.lean:2615–2623 covers odd s and maximal v, and the generic audit separately covers exact clearing. An endpoint instantiation at s=513,h=1,v=0 would test both together. At the large endpoint the clearing slack is4v+2-2*(s mod2), so it is zero there, unlike the existing maximal-v test. If useful, retain the current test and add this direct root-level instantiation. Proposed, not run.
>
> **Open questions or missing evidence**
>
> None that block the scoped Lean claim. The older-prefix consumer is still an open downstream obligation, as the scoped documentation says.
>
> I traced the negative sign to strict monotonicity and genuine summability, and the parity-free positive bound to the exact split at D-1, where the head supplies at least30C/16 and the suffix costs at most C/2. The dyadic proof clears all finite correction denominators through k+1<=K, supplies the physical index bounds for both actual tails, and yields exponent bounds4v+2-s/2 and4v-s/2-2*(s mod2) before the advertised coarsening. No asymptotic-series convergence or placement hypothesis enters. The root exports, six exact-type and guarded-axiom audits, and concrete boundary calls were inspected.
>
> Read-only coverage was the two new modules, root imports, Test.lean append, and both scoped status additions against baseline25a107fd454a3fe46d45e781db7d456fc1030a4e and verified packet SHA256b7eee46e3d881fd29d5fc094b236318305e222e7e3b7fd9c53f5549c013c1214. I read the repository and replacement procedures and both full guides. Guide SHA256 values were798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c for the Lean guide and c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b for the strategy/tooling guide. The pinned build, Test exit, early root probes, and three-axiom results were caller-supplied evidence. I ran no builds or probes.

Focused return:

> Focused recheck complete. D1 is resolved, I1 is implemented, and no new defects or open questions were found.
>
> D1 resolved. Both status summaries now explicitly require N>0 for the shift-one negative remainder, matching the Lean theorem.
>
> I1 implemented. Test.lean:2625–2639 directly instantiates both endpoint conclusions at s=513,h=1,v=0, retains both signs and error bounds, and separately invokes integer clearing at equality. At the large endpoint E=774 and K=6, so4E=K(s+3)=3096. The maximal-v audit remains.
>
> I verified the final Test.lean hash and confirmed both proof modules and root imports match the original review scope. Both guide hashes were unchanged. Test and diff-check success were caller-supplied evidence. I ran no builds or probes.

Final Test SHA256bdc17fa09111a9d0a4f094eae1fb82e39b5efa36fa66cfc6c3fb496810a1170f.
The additional fixture first triggered definitional normalization of large
natural powers at literal indices. Preserving the actual theorem's index
expressions repaired it; no recursion/trust option change. Test exit0.


## Actual suffix and initialized prefix bracket — 2026-11-29 UTC

Independent Sol/Medium `/root/actual_suffix_bracket_review` reviewed exact
packet `/tmp/pi-m4-suffix-review/scope.txt`,
SHA256a9004993da60e01e92af9ae059093c76b68c9b6e38d8b6ad52ef093ca865a116,
baselinea417ef58137ee2f29edea40de4c476536e896f65. Scope: new ShiftedSuffix,
refined private estimates/new public endpoint bound in ShiftedTailShadow,
root import/Test append and routine blueprint/owner status hunks. No pending
Taylor/Stirling packet, unrelated prompt edits or Frobenius work in scope.
Original source4a421449343ddaa6f751f7e5444d21c2b664ad23defffcc762682c9aecc0649d;
Shadowad286d341b850ce537816c3a317f2c803ee412c4ee10039fa0089e5ffa1d0488;
root0c19289b40f522faad4a483cb01ed41b248a122a18edbe8b4d5d57b8c6e6e661;
initialTest9b93096bc33602f55cda577950a76129a43a25be44312246d714e8ecc09b342c.
Full pinned build7265jobs, Test exit0 and seven guarded standard3 axioms.
Early root definition probes explicitly check two physical suffix terms and
empty block; a one-coefficient endpoint consumer and target(0,1) conditional
transfer audit retain the actual theorem hypotheses. Caller evidence only.

No D. I1 total-definition/supported-identity domain clarification and I2
concrete odd-s equality bracket consumer implemented, final Test exit0.
Focused review passed. Q1 actual older-prefix placement remains open,
blocking V/M4 but not this conditional component. Full initial return follows.

> Verdict. The exact scoped change establishes the actual finite BBP suffix identity, its positive dyadic integer error, and the initialized prefix bracket under the original shift bounds for every s>=512, including odd s. The interval transfer uses the actual recurrence at N+j+1 and still requires older-prefix placement with the stated margin. It proves no target hit, joint-grid result, or V/M4 conclusion.
>
> Defects. None found.
>
> ShiftedSuffix.lean:16–89 removes one term from a convergent tail and telescopes over exactly N-1,...,N-B, excluding the anchor. The far tail is integer plus a positive error and the near tail is integer minus a positive error, so subtraction adds the errors.
>
> ShiftedTailShadow.lean:15–82,163–192 preserves the original private premise D<=s/2+2. With L=log_2(s+2), the polynomial exponent is bounded by s/4+s/9+2s/51+8<=5s/12, with slack5s/306-8>0. The endpoint exponents are at most2-s/3 and-s/3, respectively. The existing public statements are unchanged.
>
> ShiftedSuffix.lean:114–220 clears the older endpoint with exponent slack4v+2-2(s mod2)>=0, so the odd case is retained. Its positive error is at least1/(8N) and strictly exceeds the actual output tail, which is positive and bounded above by1/[64(N+j)^2]. The frozen lift has the opposite sign and uses bbpTail N, not the suffix's bbpTail(N-1). Thus the displacement is delta=epsilon_1-bbpTail(N+j), strictly between zero and the margin. Lines244–261 remove the integer lift without wraparound using the actual recurrence bridge.
>
> Nonblocking improvements. I1 — At ShiftedSuffix.lean:44–51, document that B<N is the supported endpoint-identity domain. The definition is total, so overlong blocks can repeat coefficient zero through natural subtraction, for example N=3,B=4. A docstring clarification is sufficient and does not require changing the API.
>
> I2 — Test.lean:2678–2691 already checks the general bracket type. An optional concrete root-level instantiation at s=513,h=1,v=0, using dyadic_shadow_h_one_admissible, would exercise the exact odd clearing boundary without supplied admissibility assumptions. This is an unrun regression suggestion, not a missing proof.
>
> Open questions. Q1 — The first unsupported implication remains supplying hentry at ShiftedSuffix.lean:247–250 for every target interval at cofinally many actual output indices. The next decisive result would supply that placement for the same admissible s,h,v, then explicitly consume shifted_prefix_interval_transfer. This is open M4 mathematics, not a blocker for accepting the scoped conditional result.
>
> Reviewed baselinea417ef58137ee2f29edea40de4c476536e896f65 and packet SHA256a9004993da60e01e92af9ae059093c76b68c9b6e38d8b6ad52ef093ca865a116, including the scoped documentation hunks. Read AGENTS.md, the replacement and disposition procedure, and both full guides. The guide SHA256 values were798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c for the Lean proof guide and c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b for the strategy/tooling guide. Independent checks were read-only source and diff inspection, hash verification, and the tracked Lean diff whitespace check. Build, root probes, and the seven guarded standard-axiom audits are caller receipts, not reviewer runs. Unrelated dirty work and the pending Taylor/Stirling packet were excluded.

Focused return:

> Focused follow-up complete. I1 and I2 are implemented. No new defects or acceptance blockers.
>
> I1. ShiftedSuffix.lean:44–48 documents the endpoint identity’s B<N domain and explains why the total definition can repeat coefficient zero outside it. The definition and proof are unchanged.
>
> I2. Test.lean:2747–2757 explicitly applies the full bracket theorem at s=513,h=1,v=0, where the clearing slack is zero. It proves admissibility via dyadic_shadow_h_one_admissible and retains both strict inequalities for the actual output. The original fixtures and guards are unchanged.
>
> Q1 remains open for M4. The new test exercises the bracket, not older-prefix placement or visitation.
>
> Both source hashes match the caller’s follow-up. I compared both revisions to the original packet under the same review guides and verified the tracked Lean diff whitespace check. The passing build and Test runs are caller receipts. No files were edited, and the Taylor/Stirling packet was excluded.

Final source eac91378518d3908cfe483a9c62fd0807d0458b8b2ce27812fa7f57001511a67;
Test55c96cbf14db6f4ffbfbc4c80de8dcffbfb34b53031476a495c426a79f1a0a8e.


## Actual Taylor/Stirling finite residue bridge — 2026-11-29 UTC

Independent Sol/Medium `/root/actual_taylor_weights_review` assessed exact
packet `/tmp/pi-m4-taylor-review/scope.txt`,
SHA256df916f7b7e5ba3d619bea4c6ac4b23907ab3d1587e3adf64c602cb5d943bf581,
baseline7b983b716082664d44831a14002c65f1de071440. Scope: new
MomentTaylorWeights, root import/Test append, new blueprint row plus raw-row
status and owner last section. All unrelated user/Frobenius work excluded.
Sourcec67253ec4ac44b8781063d56e49ef0cc69bd5fade1723e8e0a36705c4483d375;
root2fdb0b555e6f0a2cff8ebdab76a630e90e8a38c317421cbedcf75393ed300f1f;
initialTestadfb99b9b8855a7d663cf148faf0780984d6c60b6a0fa1237c2557562274ec41.
Astra author packet f6ff4d702dc624d887fc6da7a97de6c8541e578fe3449387046abd821faf2711
and probe e6972ce01b93f9fbf860dfabf8389d4b4a1e9b358054d8e0bb5b8fc642dd1d4d
remain immutable in `/private/tmp/momentbridge.5rXH3r7S/`. Parent integrated
explicit exposed definitions/private helpers/public Mathlib types and signed
Taylor/Pascal proofs. Worker and parent builds are separately stated evidence.

Parent full pinned build7291jobs, Test and early root definition probes exit0;
six new guarded axioms are propext,Classical.choice,Quot.sound only. Root
consumers include signed negative shifts, actual P2(-1)=-39, odd order7,
constant-moment cancellation and actual integer-representative existence.
Initial audit failures were finite-choose normalization/cast elaboration,
repaired without mathematical hypotheses or trust-option changes. No new
external dependency or pin change. All reviewer checks were read-only.

No D or blocking Q. I1 stale row reference corrected, I2 exact known-value
factorial cutoff k=c=Q=2 added and Test exit0; focused review passed.
No dyadic permutation, grid geometry, canonical placement or V/M4 result.
Full initial review follows.

> Verdict. The frozen diff establishes the actual BBP moment-to-residue bridge for every natural order and signed integer shift. The weights depend only on the cutoff, and the proof uses the actual geometric moments rather than defining them by the desired formula. This accepts the finite-weight bridge, not the dyadic permutation, initialized phase placement, or M4.
>
> The critical link is MomentTaylorWeights.lean:99–173. Matching Taylor coefficients through order k gives the polynomial model the same triangular recurrence as the actual geometric moment in TailAsymptotics.lean:295–325. The coefficient of the current moment is one, so strong induction identifies the two. At MomentTaylorWeights.lean:182–236, every omitted term carries an i! with i>=c, so Q|c! kills it. The shift then recombines to(8D-a)^k with the same weights for all k,D. The odd-order minus sign is correct, and the parity corollary retains2|c!. Modulus zero has an impossible premise, modulus one is valid, and existing integrality supplies the representative required by the residue theorem. I found no analytical convergence claim beyond the already checked geometric moments.
>
> Defects. None.
>
> Nonblocking improvements. I1 — Update a stale cross-reference. docs/proof-blueprint.md:94 still says the next row is the finite expansion. The inserted Taylor/Stirling row is now next, and the expansion is at line96. Name the expansion row directly. A prose inspection is sufficient.
>
> I2 — Add a concrete cutoff test when useful. The quadratic audit at Test.lean:2848–2853 uses k=2<c=6, so it does not exercise the cutoff in a case with a known actual integer value. Reuse D=-1,z=-39 with k=c=Q=2. Explicitly instantiate the bridge and independently reduce the right-hand side using the two weights1,-1 from u0=0,u1=-1. This is optional because the generic proof handles the cutoff and the existing odd-order audit already instantiates k>c. Proposed test not run.
>
> Open questions or missing evidence. None blocking this bridge. The first unsupported downstream step is the Lean dyadic lifting and permutation consuming the odd-order residue theorem. Even a checked permutation would not identify the canonical initialized carry or prove visitation.
>
> Coverage and evidence. Reviewed the exact packet at baseline7b983b716082664d44831a14002c65f1de071440, SHA256df916f7b7e5ba3d619bea4c6ac4b23907ab3d1587e3adf64c602cb5d943bf581. Independently verified the baseline, packet hash, and that the frozen new-file text matches the production file. Read AGENTS.md, the replacement/disposition procedure, and both guides in full. The Lean guide hash is798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c. The strategy/tooling guide hash is c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b. Inspected the root export, exact type consumers, and six guarded axiom audits. The successful pinned build, root probe, and Test.lean run are caller receipts, not reviewer executions. No builds, probes, edits, or Git mutations were performed during review.

Focused return:

> Both improvements are implemented. No new defects or acceptance-blocking questions.
>
> I1. docs/proof-blueprint.md:94 now names the shifted-tail finite expansion row directly.
>
> I2. Test.lean:2874–2894 explicitly applies the residue bridge at k=c=Q=2,D=-1,z=-39. It separately derives the two weights1,-1, reduces the finite sum to1 mod2, and joins the equalities with hcut.trans hright. The earlier signed, odd-order, and integrality tests remain intact.
>
> The revised Test.lean SHA256 matches0f45235f3d92ad50e53b6d3a7a0868fd44e0ec5f5bc606b52b28244f431b76b9. The production module and root export are unchanged from the first review. Both guide hashes are unchanged. Test session3911 and git diff --check passed per caller receipts. This follow-up was read-only and did not rerun them.


## Actual moment dyadic residues and complete coverage — 2026-11-29 UTC

Independent Sol/Medium `/root/actual_moment_grid_review` assessed exact
packet `/tmp/pi-m4-residue-grid-review/scope.txt`,
SHA2562ab7d3b7d04e24faefccbc64efa515c7cf7dbb7b8d558091ec60f01329491ee3,
baseline958c4e5de8fa40b4b92f1080dfe6e7009d7c0709. Scope: new
MomentDyadicResidues/MomentResidueGrid, root two imports/Test append,
new blueprint row and owner last section. All unrelated work excluded.
Worker source9c2917b7bdc3b59b4c8b7787d470f1ef6dad62263a121c73956906ab2e2d233d
and probe33349666aeacb14b5327f02bed8f704e28c755deafc71b0ea618d042d6c1ee58
in `/tmp/pi-m4-actual-moment-dyadic-worker/` are frozen; parent copied the
source unchanged and added the binary/coset covering proof.
Grid sourcee1d267e39fdeebec1d2bfff7d8d32eb514b01156f316c513698340ea58b77bd6;
rootbd62637da0c71a219869b2497ca77826a7432b69906f67c9b84f67fa1129e76b;
Testb2288990a26fb8951f74722a32ca01970384066cc8a145242265d1cff45ea0a3.
Parent full pinned build7295jobs, Test and early root interface/boundary
probe exit0. Three guards standard3. Negative signed stride and exact
vanishing-order boundary i3,k7 plus both minimal-precision labels exercised.
The worker's concrete probe first hit WHNF normalization timeout; four
explicit small equalities repaired it, without trust or recursion options.
Parent binary proof initially rewrote its parity hypothesis into itself;
targeted rewriting repaired elaboration, not a mathematical assumption.

No D. I1 common-output/slot-dependent amplification wording clarified,
focused recheck passed. Q1 one-slot analytic composition, uniform error
and canonical placement remain separate; no V/M4 conclusion. The exported
grid states complete coverage in q slots, without a separate uniqueness
contract. Full initial return follows.

> Verdict. No blocking findings. The patch establishes that actual shifted BBP moments at odd orders k>=3 are7 mod8, proves the signed dyadic increment under i+4<=k, and uses it to cover every7 mod8 class modulo16^t in the specified2^(4t-3) slots. The exported grid theorem states coverage, not a separate uniqueness contract or a visitation result.
>
> Defects. None. In MomentDyadicResidues.lean:53–159, the two moments use the same finite Taylor weights at the same factorial cutoff. Even bases vanish modulo2^(i+4). For odd bases, the exponent step is periodic, the shift has square zero, and its linear coefficient is odd even for negative d. The actual odd-index weight sum then gives the half-modulus increment. The mod-eight proof at lines161–212 reduces to the actual value P3(0)=415. In MomentResidueGrid.lean:15–123, normalization divides an exact multiple of eight, and the two binary branches preserve or flip precisely the next bit. The slot formulas supply the required odd order and lower bound, and t>=1 makes4t-3+3=4t valid without truncated subtraction. The signed boundary audit and both minimum-precision labels explicitly instantiate the exported theorems.
>
> Nonblocking improvements. I1 — Clarify the common output in docs/m4-fourier-windows.md:3370–3371. Call E_ell=ell*d-t=j+D_ell the slot-dependent amplification exponent at the common output M+j. The formula is correct, but “common output exponent” could be read as requiring a single exponent for all slots. Check the wording against the preceding JG identity. This is documentation-only.
>
> Open questions. Q1 — Analytic consumer, later scope. The arithmetic coverage does not yet assemble the older-prefix grid. The smallest next check is a root-level composition of the finite tail expansion with one slot under d>=4t,1<=D_ell<=M/2, and E_ell=j+D_ell, showing that lower terms clear integrally, the final term has denominator16^t, and the remainder retains the scaled SE bound. This check was not run. Uniform error across the slots and the canonical carry remain separate. Restoring the matching tails gives the same phase in every slot, so arithmetic coverage cannot establish target placement or V/M4.
>
> Coverage and limits. I read AGENTS.md, the replacement/disposition procedure, and both full guides. The proof guide SHA256 was798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c and the strategy/tooling guide SHA256 was c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b. I verified packet SHA2562ab7d3b7d04e24faefccbc64efa515c7cf7dbb7b8d558091ec60f01329491ee3 against baseline958c4e5de8fa40b4b92f1080dfe6e7009d7c0709, compared both new modules byte-for-byte, inspected the scoped root, tests, and documentation, and ran a read-only whitespace check on the scoped tracked root, tests, and blueprint. The pinned build, Test.lean run, and early root probe are caller receipts, not independent runs. The three guards cover only the allowed standard axioms. I made no changes and ran no Lean builds or probes.

Focused return:

> I1 is resolved. The revised note correctly distinguishes the common output M+j from the slot-dependent amplification exponent E_ell=ell*d-t=j+D_ell, matching the preceding JG identity. The edit does not extend the arithmetic coverage claim to analytic placement or visitation.
>
> Defects: none. Further improvements: none. New questions: none. Q1 remains open and was outside this follow-up.
>
> This was a read-only prose check against the same baseline and both previously read guides, whose hashes were unchanged. I ran no Lean checks and made no changes.


## Actual joint-prefix grid and matching-tail collapse — 2026-11-29 UTC

Independent Sol/Medium `/root/actual_joint_prefix_review` assessed exact
packet `/tmp/pi-m4-joint-prefix-review/scope.txt`,
SHA2566780b1b1165715397ac2deadb653f49bb9394cbdb08af4b3956ab331b8fd91d4,
baselinea69a70863b1e2ddfbb1092602588daf26ac79a3f. Scope: new
JointGridBounds/JointPrefixGrid, root imports/Test append, blueprint status
updates/new row and owner last subsection. I1 focused status fix also
updated the preceding arithmetic-status paragraph; no unrelated edits.
Bounds immutable worker source92535c2e045c1145211d3f8bf50767c6501d31db063ff9732504534e1946cada;
probe c19f6dfa8f4eb5e5728d1095db809392dff940839ed1b7b94b40d3f2ab34cffa
in `/tmp/pi-joint-grid-error.lu368g6W/`, with pinned warningAsError receipts.
Prefix source30901f30f1a1309996de5e426a9bf41493f1921a2ce0f2132709a0142e96e4b8;
root93b03a37d6831ba9c7964d923fea0dfbbf8945b35b64ba77dcc733d0e609d26c;
Test1ef63801cba33af08d42f785e335f3cb0a6cf12862551c421bce8df2bbf7a825.
Parent full pinned build7299jobs, Test and early bounds root probe exit0,
six new guarded standard3 axioms. Physical first nonzero residual, D=N
exact endpoint/restoration, first/last grid slots, and a nonvacuous full
grid at s2048,h1,v128,t1,label15 explicitly consume the exported contracts.

Early production build caught a missing direct own-module import hidden
by scratch's full-root import. The explicit ShiftedTailShadow import fixed
it; no external dependency/pin change. A Real16^2 concrete-fixture mismatch
was repaired by numeral normalization; no mathematical premise changed.
All trust policies preserved. No D. I1 stale analytic-status/specific-endpoint
wording implemented and independently rechecked. No blocking Q. Actual
canonical carry and the specific suffix endpoint's placement remain open;
arbitrary sampled-grid hits are a different contract. Full returns follow.

> Verdict. The scoped Lean changes establish the actual common-output older-prefix grid at the stated admissible shifts and precision, including every7 mod8 label and the bound16^(-t)2^(-s/4). Restoring each matching tail gives the same16^(N+j)pi. This meets the grid checkpoint, not canonical placement or M4 visitation.
>
> Defects. None in the reviewed scope. JointGridBounds.lean:95–185 derives8q=16^t, eliminates truncated subtraction before using the exponent identities, and obtains K*log_2(s+2)<=11s/32. The scaled estimate at lines186–202 has exponent-s-2+11s/16<=-s/4. JointPrefixGrid.lean:18–43 clears exactly the first K-1 terms. Lines47–88 preserve the inclusive cutoff, the actual remainder, and the sign of the integer residue adjustment. Lines109–132 use evenness only for the odd stride, justify both signed casts, and use the same slot to choose the actual error and the prefix. The proof does not assume placement or replace an actual moment, prefix, or tail with a model.
>
> Nonblocking improvements. I1. Update the status wording in docs/m4-fourier-windows.md:3368–75,3403–07. The preceding arithmetic section says the analytic consumer “still needs” facts now supplied immediately below. Distinguish what the residue theorem supplies on its own from what the new analytic assembly checks. Also qualify “older-prefix target placement” as placement of the specific suffix endpoint used by shifted_prefix_interval_transfer(ShiftedSuffix.lean:246–252). The sampled grid and that endpoint are different: every grid slot has D>=2(s+3)-v-1>s/2+2. The paper section already distinguishes arbitrary grid-sample hits from recurrence visits. A read-back of the two adjacent paragraphs against these contracts is the smallest check.
>
> Open questions or missing evidence. None blocking this checkpoint. Canonical same-output carry selection and the specific suffix endpoint’s placement remain open. The identities here cannot decide them, since matching-tail restoration removes the grid and leaves only the common phase.
>
> Coverage and limits. Read-only review of baselinea69a70863b1e2ddfbb1092602588daf26ac79a3f and packet SHA2566780b1b1165715397ac2deadb653f49bb9394cbdb08af4b3956ab331b8fd91d4, with unrelated changes excluded. Applied AGENTS.md, the replacement and disposition procedure, and both full guides. Lean guide SHA256798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c, strategy guide c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b. Inspected the two modules and their hashes, root exports, full-contract examples, physical and nonvacuous boundaries, six guarded audits, scoped whitespace, and status claims. The pinned build and Test.lean exits, early root probe, and guarded axiom results are caller receipts. I did not run Lean, mutate files, or independently obtain elaborated declarations.

Focused return:

> I1 implemented and verified. The owner notes now distinguish the residue theorem from the analytic grid assembly. The owner notes and blueprint both distinguish arbitrary grid-sample hits from placement of the specific D=floor(s/2)+2 suffix endpoint required by shifted_prefix_interval_transfer.
>
> No new defects, improvements, or acceptance-blocking questions in the status-only diff. I checked the revised wording against the theorem and confirmed both Lean module hashes were unchanged. The passing whitespace check was a caller receipt. I ran no Lean checks and made no edits.


## Actual quarter-anchor comparison classifier — 2026-11-29 UTC

Independent replacement reviewer `/root/actual_quarter_classifier_review`,
fresh Sol/Medium, completed the read-only review. Baseline
 aa51f6fa55aa28bd7be19cc871f430d8f3be6599; exact task-only scope
`/tmp/pi-m4-carry-integration/production.patch`, SHA256
fdf4c3907a345a19757eee73c5dc4b7995f753f19b1bff837240ead0f06c3cec.
Scope: owner CRT paper append, new blueprint row and proof-plan subsection;
all unrelated edits excluded. Both full adversarial guides and the argument-
critic skill were read; hashes are in the complete return below.

Author Astra/Medium `/root/actual_canonical_carry_astra` produced frozen
`/tmp/pi-m4-actual-carry.tQowADqd/` report/checker/receipt with hashes recorded
in the owner note. Parent replay exited0, empty stderr, byte-identical receipt:
928 actual raw moments, four miniature filters (including the opposite m1
side) and18 admissible short gaps. These finite checks do not establish the
asymptotics; neither does the separate positive-grid prototype. No new Lean
claim, dependency or axiom. Parent argument-critic pass separately retained
the missing actual high-bit placement implication; it is not independent review.

D: none. I1 explicit representatives/slot bijection, fixed(s,t) quantifier and
unambiguous even-s scale applied. I2 actual reduced-denominator paper/PNT
source linked at equation4. Focused wording recheck requested. Q1 retained:
actual target-band placement and even cofinal exceptional triggers unproved;
no V/M4 acceptance. Full returned review follows (formula typography normalized).

> **Verdict.** No correctness defect found in the scoped paper result. For all sufficiently large even s, uniformly over the original h,v,t,ell, the signed dyadic correction predicts the actual older-prefix lift below 1/q_m. For each fixed (s,t), at most Q/8 shift columns can contain an exceptional residue anywhere across h. This classifies comparisons where both residues are nonzero. It establishes neither sign distribution nor V/M4.
>
> **D — Defects.** None found. The selected negative row dominates the upper tail with strict exponent slack, and the order-M high-cutoff error is smaller than the old signed error. Moment parity gives the exact dyadic denominator, and oddness of q_m preserves the full product denominator. Circular separation gives an ordinary comparison only after excluding R=0, as done in the paper. For the column count, aligning to J=max(j_1,j_2) cancels the common prefix and leaves a nonintegral odd-denominator rational with distance at least exp(-O(s^2)), contradicting exp((-6+o(1))m). The conditional visit uses the actual amplified remainder lower bound, subtracts the tail at the new index, and keeps the +1 recurrence offset and the v+t restriction.
>
> **I — Nonblocking improvements.**
>
> - **I1.** In docs/m4-crt-phase.md:1535–1543,1638–1666, specify F=7+8k with 0<=k<q and state that the q slots biject these labels for each fixed (s,h,v,t). The checked residue surjection between equal-size sets supplies this, and the explicit representative is what the ordinary fractional-part inequality uses. State the exceptional-column bound for fixed (s,t). In docs/proof-blueprint.md:103, replace “even dyadic M” with “M=2^s=4m with s even.” The primary derivation already retains that hypothesis.
> - **I2.** In docs/m4-crt-phase.md:1543, link directly to equation (4) of m4-prime-compression.md. The comparison uses its reviewed paper/PNT result for the actual reduced denominator, not a kernel-checked asymptotic or a coefficient-clearing bound.
>
> **Q — Open.** **Q1.** The first unsupported implication is from these sign certificates to cofinal placement of the actual initialized numerator plus the high dyadic carry. For the arbitrary-target consumer, the exact missing premise is that every fixed 0<=a<b<=1 admits unbounded even s with admissible shifts for which R_W/q_m lies in the displayed interior band. For the near-zero consumer, even cofinal existence of an admissible R=0 trigger with v+t<=floor(s/16) is unproved. The short-gap exclusion, denominator factorization, and small-theta divisibility test do not supply either existential. A cofinal placement estimate for the actual residues, not a finite census, is the missing evidence.
>
> **Coverage.** Read AGENTS.md, the replacement/disposition procedure, the scoped patch at baseline aa51f6fa55aa28bd7be19cc871f430d8f3be6599 with SHA-256 fdf4c3907a345a19757eee73c5dc4b7995f753f19b1bff837240ead0f06c3cec, the relevant V contract and Lean source interfaces, and the frozen report, checker, and receipt. Read both guides and the critic skill in full. Their SHA-256 hashes are 798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c, c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b, and 46029c5cccbac5ed4a852b939a69ae333306dfc65d8e3b61e358ad8d92d3ea71, respectively. Independently checked hash and receipt identity by read-only inspection. No checker, build, or Lean probe was run by the reviewer. The caller’s finite replay and positivity prototype do not verify the paper asymptotics.

Focused follow-up returned in full:

> Focused follow-up complete. I1 and I2 are implemented and verified. The revised text specifies the canonical label range and slot bijection, fixes (s,t) for the column count, and states the even-s requirement explicitly. It also links to the actual reduced-denominator asymptotic and identifies it as a paper/PNT result, not a kernel-checked estimate.
>
> No new issue found in the wording changes. Q1 remains open, so V/M4 remain incomplete. I verified the final patch hash and inspected the changes read-only. The whitespace check was run by the caller.

Review complete; both I items accepted/applied/rechecked, Q1 retained open.
The owner opening subsequently says “No new Lean declaration” to distinguish
this published paper edit from Lean code. No mathematical change.


## Ordinary kick and cofinal four-pole lifts — 2026-11-29 UTC

Fresh independent Sol/Medium reviewer `/root/actual_ordinary_pole_review`,
read-only replacement procedure, baseline
f9e92a722e9390a10c215d4867547597b8963718. Task-only three-document patch
`/tmp/pi-m4-ordinary-integration/scope.patch`, SHA256
61606f15155408845d06a38c50354ddb1562624ae51d6f33cf72c63777ff9ae2;
owner CRT append, blueprint reference/status and proof-plan update. No
unrelated edits in scope. Both FULL adversarial guides read and hashes checked:
Lean798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c;
strategyc4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b.

Author Astra/Medium `/root/actual_ordinary_carry_astra` frozen packet
`/tmp/pi-m4-ordinary-kick.SfQFuRXZ/`, hashes in owner. Parent read all
report/checker, reconstructed and replayed unchanged: childexit0, empty
stderr, byte-identical receipt.27 explicit separating floor fixtures,8 small
folds and admissible65536 corner reductions at t1,2. These do not prove the
asymptotic claims, single-pole limit or V. No new Lean/dependency/axiom claim.
Parent's neighboring-source scan is limited context, no theorem imported.

D: none. I1 packet working directory and original child no-review status
clarified; focused recheck requested. Q1 single-pole limit and Q2 full actual
initialized target placement retained open. This accepts the paper checkpoint
only. Full returned review follows with formula typography normalized.

> **Verdict.** The exact patch supports the signed coarse-kick formula, the conditional result that the guarded cut test excludes no candidate endpoint carry at a fixed actual start, and the uniform vanishing of four signed pole lifts on the stated cofinal subsequence. The c=6 collapse criterion is an exact equivalence, but its limit and the target placement of the full initialized phase remain unproved. This is a paper checkpoint, not acceptance of V or M4.
>
> **Defects — none found.** Reindexing the finite-polynomial tail leaves precisely the n+1 row. Its remainder is strictly positive because the positive weight equals the total absolute negative weight and occurs at the largest argument. Iteration gives Δ_(v+k)−16^kΔ_v=−δ/q. The error is smaller than the rational predecessor gap uniformly, and the integral case gives the preceding integer, as required by (1). For the guarded cuts, the entire endpoint family lies within (16^k+1)/q of the same actual output. This proves indistinguishability by those floors, not attainability of every candidate or a general prohibition on avoidance arguments. The four exponent reductions give the stated signs and bounds, and the split retains the initialized head, all four remaining raw poles, and the old filter. For (3), uniformly small centered representatives force the neighboring integer discrepancies to vanish, so there is no wrap and the corner gives the exact maximum.
>
> **I1 — Reproduction wording, current documentation.** At docs/m4-crt-phase.md:1863, identify the packet as the working directory for python3 -u check.py. Attribute “no independent review” explicitly to the original child report when recording this review. The checker is in the packet, not beside the repository document.
>
> **Q1 — Single-pole collapse, open.** The centered modular-power ratio in (3) still needs a cofinal bound or a nonvanishing obstruction. A small corner residue modulo one alone is insufficient because it does not exclude intervening wraps. This question does not block the paper checkpoint.
>
> **Q2 — Full initialized placement, open and blocking V.** Even a proof of (3) leaves the initialized S_(m−2), the other poles, and the amplified filter. The missing bridge is a cofinal target-band estimate for the full phase, or another argument giving the fixed recurrence visits to every open interval beyond every threshold. For this route the transfer must keep an interior margin for the tail and the recurrence index M+j+k+1.
>
> **Evidence limits.** Read the exact three-document patch at baseline f9e92a722e9390a10c215d4867547597b8963718, AGENTS.md, the replacement and disposition procedure, both full adversarial guides, and the relevant quarter-anchor, shifted-tail, orbit and V interfaces. Verified the supplied patch, both guide, and all three author-packet SHA-256 values. The parent replay file hashes identically to receipt.txt. Inspected the checker and receipt without executing it. The 27 separating floor fixtures, eight miniature folds and admissible corner fixtures are finite arithmetic checks, not evidence for the asymptotic limits or visitation. No builds, probes, edits, external source verification, or new Lean claims.

Focused follow-up returned in full:

> I1 is implemented and verified. The reproduction note names the packet working directory containing check.py and clearly distinguishes the original child report from the completed independent review.
>
> The final patch hash matches the supplied value. The focused comparison found no mathematical changes or new defects. Q1 (single-pole collapse) and Q2 (full initialized target placement) remain open, and V/M4 remain incomplete. The follow-up was read-only. Documentation and whitespace checks are caller-supplied evidence.

I1 accepted/applied/rechecked; no defects; both Q items remain explicit.
Review complete. No kernel-checking or originality claim.


## Independent Pschill head and unselected initialized phase — 2026-11-29 UTC

Fresh independent Sol/Medium `/root/actual_pschill_coupling_review`, read-only
replacement procedure. Baseline f7357912e15c1bb67bb46e06038bda107948840e,
exact three-document task patch `/tmp/pi-m4-pschill-integration/scope.patch`,
SHA256802a410ef3374b50c79e20cf4dd0bdc17e030514ca80caf5b3377210f4c5e865.
Owner CRT append, blueprint row and proof-plan subsection; unrelated edits
excluded. Both full guides read/hashed: Lean798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c,
strategyc4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b.

Author fresh Sol/Medium `/root/actual_global_phase_discovery`; exact frozen
packet/report/checker/receipt/bridge hashes in owner. Parent read all,
reconstructed compression/sieve and source regrouping, replayed unchanged:
childexit0, empty stderr, byte-identical. Finite60 coefficient slots,
128 Euler groups,4032 normalizedstates,2 rationalenclosures,1186folds,
474 exclusive primechecks,1372 supportchecks,10 changed-entry fixtures.
No finite asymptotic/visitation inference. Parent separate source-contract
skill extraction and PDF skill visual verification do not replace review.
Both author and parent independently downloaded same PDF hash; parent viewed
both source renders. The apparent plus45 was a divergent parser rendering;
both printed pages have minus. No source erratum is claimed. No new Lean,
dependency or axiom. B1 original HasSum is already checked, distinct identity
and new denominator/sieve proofs remain paper-level.

D: none. I1 comparable coincident scale made explicit u,v=m+o(m), finite
phase sets/asymptotic arc coverage clarified. Q1 actual initialized placement
retained open. Reviewer identified old quadratic sign-to-zero interval's
precision failure; parent independently reconstructed it and integrated a
scoped derivation. Focused review requested for that paragraph and summaries.
Full first return follows with mathematical typography normalized.

> Verdict: Pass for the paper-level screen. At aligned m=15L, the actual Pschill prefix has log reduced denominator (8/3)m+o(m). The unequal-cutoff gcd formulas follow from the fixed-scale pole survival and the prime number theorem modulo4. Even with all three exact tails and all three reduced denominators retained, relaxing the initialized numerators leaves unit-preserving translated phases that can hit or avoid a target over the stated short windows. The translations lose zero initialization and the reconstructed value of pi. They neither prove nor refute V.
>
> I reconstructed the absolutely convergent logarithm regrouping and the prime fold, including the even offsets and endpoint. Both rendered source formulas show the negative offset-45 term. In the prime fold, the leading contribution has magnitude2 and the remaining absolute sum is at most3/2. That gives nonzero rational states before modular reduction, and fixing H before taking the cutoff to infinity makes the finite-state unit argument valid. The gcd and inclusion-exclusion calculations preserve actual denominator prime powers under the stated restrictions. The dyadic comparison uses the distinct aligned cutoff and its entire signed tail. It does not repurpose any checked dyadic bound at m=15L.
>
> Defects: None confirmed.
>
> I1 — Nonblocking. In the blueprint and proof-plan summaries, spell out u,v=m+o(m) for the shared (8/3)m exponent and call the translation coverage asymptotic. At any fixed cutoff there are only finitely many compatible phases modulo1. The owner section already gives the precise statements.
>
> Q1 — Open, nonblocking for this screen. The first unsupported implication is from arithmetic compatibility to cofinal target placement for the actual zero-initialized phase. For the proposed quadratic test, first exhibit a certified tail interval with Q2*eps<1/2 and a way to evaluate the necessary test from initialized data without treating the unknown W as available. At square cutoff t, the old sign-to-zero enclosure has width at least16^(2N−t)|F_t|. The odd conductor is at least exp(8t+o(t)) and |F_t|~1/(32t²), so that enclosure makes the test vacuous at large t. A sharper enclosure would still need to exclude the actual missing-word candidate, keeping the full integer part of W. Exact uniqueness under rational translation is not placement.
>
> Coverage and limits. Reviewed the three task-owned hunks only, against baseline f7357912e15c1bb67bb46e06038bda107948840e and patch SHA256802a410ef3374b50c79e20cf4dd0bdc17e030514ca80caf5b3377210f4c5e865. Read both adversarial guides in full and matched their supplied hashes. Inspected the frozen report, checker, bridge addendum, source renders, current Series/Orbit contracts, and prior compression and quadratic screens. Matched the packet hashes and compared the supplied receipt with the parent replay. I did not execute the checker, run Lean or builds, contact services, edit files, or mutate Git. Finite fixtures are evidence about the tested cases, not proofs of an asymptotic or visitation. No new Lean declaration or V/M4 acceptance is supported.

Focused follow-up returned in full:

> Focused follow-up passes. I1 is implemented in both summaries. They now specify u,v=m+o(m) and distinguish finite phase sets at each cutoff from eventual coverage of each fixed open arc.
>
> Q1 remains open, with a valid partial resolution. Scaling the quadratic prefix by a power of16 preserves its odd denominator. Any interval containing both zero and the actual scaled tail has width at least16^(2N−t)|F_t|. With the archived denominator and tail estimates, Q2*eps diverges as t tends to infinity, uniformly for N>=0. The revised text correctly limits this obstruction to the sign-to-zero enclosure and retains the need for a sharper initialized-data test, the full corrected conductor, and actual missing-word exclusion.
>
> No new defects or recommendations. I matched the final patch SHA2566628b537d6c19285f49a35ab11ecf6705f192f1c45807671be310be54b9c20b9 and inspected the changed hunks and archived estimates read-only. I did not rerun the caller’s checks. The result remains paper-level, with V/M4 open.

I1 accepted/applied/rechecked. Q1 precision substep partially resolved only
for the sign-to-zero interval; full initialized placement retained open.
Review complete. No acceptance of V/M4.


## Apéry precision bank and actual mixed-square poles — 2026-11-29 UTC

Fresh independent Sol/Medium `/root/actual_beukers_mixed_review` completed
read-only replacement review against b936f6fa16dab51e59b02f44968d9b7a97097d20.
Initial exact four-document patch `/tmp/pi-m4-beukers-integration/scope.patch`,
SHA697a59e05005d2533394031544f634b76fb681078860118701e9414e4ab88458;
focused final SHAcecdeddaa8bc7644fd1526b8d51bf9ffd334bc4b4f7b50e8bde4084941a47eb3.
Owner shared-residuals append, CRT downstream link, blueprint and proofplan;
unrelated dirty work excluded. Both full guides read: Lean
798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c,
strategyc4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b.

Author fresh Astra/Medium `/root/actual_quadratic_precision_astra`. Frozen
core/mixed/checker/receipt and all source hashes in owner/packet. Parent
read every report/checker, independently reconstructed finite-bank heights,
Wald application, exact mixed residues and aggregate/density bounds. Unchanged
checker replay exit0, empty stderr, byte-identical receipt:13 integral
coefficient identities,481 Wronskians,59 modified-entry certificates
(32 avoiding,27 hitting),104 old-pole and284 fresh-pole checks,512 raw
compressed states,344 prime folds and actual exception n19,p113. None
certifies asymptotics or actual visitation. Parent visually checked source
renders; Beukers available facsimile is a Russian translation, not original
English. Source-contract/PDF skills provide mapping/evidence, not review or
kernel certification. No new Lean declaration, dependency or axiom.

D1 accepted/fixed/rechecked: H-sign does not affect p² cancellation, since
C changes by SH of pole order<=1; it does affect real leading cancellation
and the stated p1 residue. I1 accepted/applied/rechecked: changed reconstructed
W+h is not a changed value of pi. Q1 actual zero entry/word-conditioned
placement retained; universal rational-entry equivalence is not preservation
of a specific cylinder or of this quadratic tail. Density statements do not
select dyadic anchors. Full returned consolidated review follows, with
mathematical typography normalized. Closing the pending marker is status
only, as explicitly allowed by the focused return.

> Verdict. The corrected four-file patch supports the paper-level Apéry precision and finite-bank claims and the mixed-square conductor bounds. No defects remain after focused recheck. It does not establish an actual initialized visit, and V/M4 remains incomplete.
>
> D1 — Fixed. The original patch overstated the dependence of double-pole cancellation on the sign of H. Negating H changes C by SH, which has pole order at most one in the band because only one head can be singular. The corrected text properly distinguishes this invariance from the sign-sensitive real cancellation and simple-pole formula.
>
> I1 — Implemented. The revised wording distinguishes the actual zero-initialized heads from artificial translates. Adding h preserves the oriented head differences and individual tails but changes the reconstructed common value from W to W+h, not the constant pi.
>
> Q1 — Open, blocks V only. Every nonzero rational edit of bounded height is rejected, but the actual zero edit passes every test, including under hypothetical avoidance. The checked rational-entry equivalence concerns universal late visitation, not preservation of a specified avoided cylinder or compatibility with the same quadratic tail. The mixed-pole density bound cannot select a sparse dyadic anchor either. The next decisive evidence would be a word-conditioned contradiction for the actual entry or an absolute guarded hit meeting the checked transfer’s same-anchor, shift and margin premises.
>
> I independently reconstructed the full-denominator gate, recurrence-defect clearing, Cramer height bound, Waldschmidt specialization and rational evaluation margin. I also checked the mixed principal and simple residues, the fixed-block root count before taking the large-block limit, the raw compressed positivity argument, and the real asymptotic. These support the stated16R+o(R) raw exponent,88n/3+o(n) mixed upper bound and56n/3 density lower bound, not an exact mixed exponent or circular placement.
>
> Coverage. Read the complete initial patch at baseline b936f6fa16dab51e59b02f44968d9b7a97097d20, SHA697a59e05005d2533394031544f634b76fb681078860118701e9414e4ab88458, and compared the focused final patch, SHAcecdeddaa8bc7644fd1526b8d51bf9ffd334bc4b4f7b50e8bde4084941a47eb3. Read AGENTS, the replacement procedure and both full guides, Lean adversarial798c3cc9…667c and strategy/toolingc4a04d75…d3b. Inspected the frozen reports, checker and receipts, the relevant Lean interfaces and prior paper reductions, and the supplied Beukers translation, JIS and Waldschmidt page renders. The original English Beukers facsimile was not inspected. Checker replay and docs validation are caller receipts. I ran no checker, build, or Lean probe and made no edits. The patch’s “focused recheck pending” marker can now be closed.


## Actual quadratic word-scale comparison — 2026-11-29

Fresh Sol/Medium `/root/actual_word_scale_review`, read-only replacement
review at baseline39bf3a0d901e95e5a187d3b65a7fed83e02508a2. Initial exact
four-file patch SHA49b83871bc95981d1414f06bbcc18719238f9dc445772fc8682863ee0c536a2b;
focused final e1d3d0797ceedae3bf35f93c78634a08cf4456c6c55d9e3df8e3d3f3a14123c9.
Scope: shared-residuals append, CRT pointer, blueprint and plan. Both full
adversarial guides and their hashes confirmed below. Author Astra/Medium
actual_word_mixed_phase_astra; immutable packet hashes in owner. Parent read
full reports/checker, reconstructed mathematics, viewed primary source
pages1–3 and replayed unchanged: exit0/empty stderr/identical receipt.
Finite fixture/control limits recorded in owner; no actual digit census,
new Lean theorem, joint upper bound or V claim. Docs94/diffcheck pass.

Dispositions: no D items. I1 notation/pole wording implemented and focused
verified. I2 frozen checker path/control-specific evidence implemented and
focused verified. I3 optional paragraph relocation implemented verbatim into
the actual comparison subsection; no mathematical change. Q1 unresolved for
V, not this conditional note: cofinal no-wrap primes give literal root-block
equalities but no upper estimate. Parent/reviewer factor-four comparison
shows this total count is equivalent at the proposed scale to ordinary
actual digit-block collision energy. Suspend source-only cancellation as a
way to prove this count; the next question must supply actual selection input.
No new independent arithmetic saving has been established. Full returns
follow, with mathematical typography normalized; no content omitted.

### Initial review

> Verdict. The exact diff gives a valid paper-level conditional reduction for the actual initialized square-root prefixes. Failure of universal late visitation forces the stated total and near-shift collision lower bounds at every sufficiently large prime. The required cofinal-prime upper bound is unproved. The source-only estimates and CRT identity do not supply it, and V/M4 remain incomplete.
>
> I reconstructed the reduction as follows.
>
> - The guard from a closed hexadecimal cylinder strictly inside a permanent hole transfers eventual avoidance to the true digit tail. At H=floor(log_16 p), the disjoint h-chunks give at most C_w p^s actual blocks. The two endpoint errors Z−P∈{0,1} give at most four translates. Telescoping the reviewed physical row difference has the stated sign and normalization, so V−G=−4J_z modulo p. Cauchy–Schwarz gives the total collision energy ≫_w p^(2−s). Distinct shifted poles, a surviving r=1 coefficient, and degree at most 7H after clearing denominators give at most 7H|I| source-equal pairs, including the diagonal. This is negligible at both stated thresholds. On full blocks of length L, the summed bound is ≫_w pL/p^s, with 0<|n−m|<L after subtraction. Parseval uses the energy before subtraction, and removal of the zero frequency still leaves a joint sum ≫_w p^(1−s/2) at some nonzero frequency.
> - Cochrane–Pinner applies at extension index one, with multiplicative input identically one, all finite poles simple and split, and polynomial part of degree zero or one. A surviving simple pole rules out additive degeneracy, including after linear completion twists. The complete bound and the interval Fourier L1 cost give O(H sqrt(p) log p) for the pure source scalar sum at the varying frequency. This is not an estimate for the root-block-weighted sum. Fixed-dimensional Haar convergence is used only at fixed dimension.
> - For the wider CRT band, the p²-scaled rationals are p-integral and share their first digit. Subtracting the next digits gives 4Z_n mod p even at double poles. The CRT coefficient reconstructs tZ_n/Q on the circle, and PNT gives exponentially small real approximation error. If Z_n mod B=w, then fract(W_(n−h)) lies in the guarded cylinder enlarged by o(1)/B, since W_n−Z_n=fract(sqrt(T_(2n)))−(sqrt(T_(2n))−W_n). Thus the guard handles the floor crossing without identifying P_n with Z_n. The signed sum is a restatement of root-word exclusion with a small approximation error, not an independent proof of exclusion.
> - The entropy argument controls the unknown initial state by a finite grid and sums the exponentials over all grid starts. At each fixed start the triangular forcing-to-states map preserves product Haar. After taking p→∞ at fixed grid and length, the order h→∞ then epsilon→0 yields the variational bound with cost log16. The null-set argument and clipping prove the density and entropy bound. The independent short-interval state construction does attain the entropy bound with product-Haar increments. It tests what the source law alone can imply, not the actual initialized selection.
>
> The prior cubic screen already has a word-compression lower bound on collision energy, with a different lag family and approximate real return test. The new result uses exact root-prefix residues at the logarithmic length and removes source-equal pairs. Neither establishes a saving over the required arithmetic count, and the documentation does not claim a proved improvement or novelty.
>
> Defects
>
> None that invalidate the conditional reduction or its stated scope.
>
> Nonblocking improvements
>
> I1 — docs/m4-shared-residuals.md:668,682,708. Avoid using H for both Shat_n and the critical length. In the CRT paragraph say “the two old heads collectively contain one p-pole, in the active head.” The current “every old head” wording can suggest each separately has a pole, contrary to the calculation above it. These are local wording repairs.
>
> I2 — docs/m4-shared-residuals.md:712,748–758. Point the bare check.py command to the frozen packet and distinguish fixture coverage by control. The one-step and multistep loops use P, zero, and 3·16^n. The CRT loop uses Z. The fixtures therefore do not separately replay old-band Z-telescoping, which is justified by the general-K paper identity. A more explicit evidence sentence is sufficient for this diff.
>
> Open questions / missing evidence
>
> Q1 — docs/m4-shared-residuals.md:700–702, docs/proof-plan.md:1327–1337. What initialized square-gap input can bound the actual near-shift count below p^(1+(1−s)/2) on a cofinal prime sequence? A focused first case is 2b<p<4b for b=16^H, a cofinal prime family by PNT. Since J_z∈[−b,b], congruence of two J_z values becomes literal equality there. This removes wrap without replacing the actual Z, but does not itself give a bound. Q1 does not block acceptance of the conditional paper note. It blocks claiming that this route proves V.
>
> Coverage and limits. Reviewer /root/actual_word_scale_review examined baseline39bf3a0d901e95e5a187d3b65a7fed83e02508a2 and exactly the four-file patch with SHA25649b83871bc95981d1414f06bbcc18719238f9dc445772fc8682863ee0c536a2b, excluding unrelated dirt. I read AGENTS.md, the replacement procedure, and both guides in full.
>
> - docs/code-reviews/lean-adversarial-review-prompt.md — 798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c
> - docs/code-reviews/lean-proof-strategy-and-tooling-review.md — c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b
>
> I read the frozen reports, checker and receipts, verified their supplied hashes, and visually inspected printed source pages1–3. That verifies the source statement and its applicability, not the proof of Theorem1.1. I verified byte-identical receipt hashes with the parent replay artifact. Its exit status, empty stderr and docs checks are caller evidence. I did not rerun the checker or any build, edit files, or assess a new Lean declaration.

### Energy follow-up

> Focused verdict. The factor-four energy comparison is correct and sharpens the scope of the reduction. At each fixed word exponent s<1, the total joint little-o criterion is equivalent, along the same cofinal prime sequence, to the true ordinary block-energy criterion. It supplies no upper bound on either count.
>
> Let x_(j,r) count indices with J=j and J_z≡r mod p. Each row has at most four occupied columns because J_z=J+a−bc, with a,c∈{0,1}. Each column has at most four occupied rows because fixing (a,c) determines j mod p, and 0≤j<b≤p makes that residue injective. With S=sum_(j,r)x_(j,r)², the row and column energies both lie in [S,4S]. Hence E_P/4≤E_Z≤4E_P. Subtracting at most 7H|I| source-equal pairs gives E_P/4−7H|I|≤N_p≤4E_P. Since H|I|=O(p log p)=o(p^(2−s)), both directions of the little-o equivalence follow.
>
> The same calculation works block by block for the chosen disjoint L-blocks. Summing over those blocks still discards at most 7H|I| pairs in total, which is also o(p^(1+(1−s)/2)). This compares the two within-block energies, not the count over every pair with 0<|n−m|<L.
>
> Defects. None in the proposed supplement.
>
> Nonblocking improvements. No new items. The prior I1/I2 wording and fixture-coverage fixes remain appropriate.
>
> Open questions. Q1 remains open. No actual ordinary-block or root-block upper estimate follows from this equivalence. The supplement makes clear that the total cofactor count re-expresses the ordinary block-energy question up to constants and a negligible subtraction.
>
> This was a read-only mathematical follow-up to the same baseline and scoped review. Both guides were read in full in the initial review. No new checks were run, no files were edited, and no final wording or new Lean assertion was verified in this follow-up.

### Final wording review

> Final verdict. The final patch remains a valid paper-level conditional reduction for the actual initialized square-root prefixes. The energy supplement correctly shows that the total joint criterion is equivalent to ordinary digit-block collision energy at the proposed little-o scale. The within-block comparison does not claim to cover every close pair. The upper estimate remains unproved, and V/M4 remain incomplete.
>
> Defects. None remaining.
>
> Nonblocking improvements.
>
> I1 implemented and verified. Shat no longer collides with the critical length H, and the wider CRT discussion correctly places the sole old p-pole in the active head.
>
> I2 implemented and verified. The command points to the frozen checker. The note distinguishes the CRT checks using Z from the recurrence fixtures using P, zero, and 3·16^n.
>
> I3, optional placement. In docs/proof-plan.md, the final “For this comparison” paragraph appears after the implementation-order conclusion, away from its referent. Move it into the actual quadratic comparison subsection or give it an explicit cross-reference. This does not affect the mathematics or acceptance of the note.
>
> Open questions. Q1 remains unresolved. Restricting to cofinal primes 2b<p<4b removes wrap, but no actual square-gap or block-repetition upper bound follows. This blocks claiming V, not accepting the conditional reduction.
>
> Coverage. I verified baseline39bf3a0d901e95e5a187d3b65a7fed83e02508a2 and final patch SHA256e1d3d0797ceedae3bf35f93c78634a08cf4456c6c55d9e3df8e3d3f3a14123c9, then compared it with the original four-file patch. The initial full-guide, frozen-evidence, and primary-source review remains applicable. The docs and diff checks are caller evidence. I ran no checker or build and made no changes.


## Initialized quadratic reflection and canonical gaps — 2026-11-29

Fresh independent Sol/Medium actual_square_gap_review completed initial and
focused read-only review againstf3eb3b1932ded131f09d24714bb74e50bce34009.
Initial exact fivefilepatch24485fd8c26b22ccad932c8de738e977a84862ff5cc1e0de5e958c834ad3a0eb;
finale878bc4092b06a65526a0987fb134583a6e555b4f6f8466e247322f75028bcc0,
under `/tmp/pi-m4-square-gap-integration/`. Scope shared-residuals append,
two-adic/CRT links, plan, blueprint; unrelated dirty work excluded. Both full
guides read, hashes below. Frozen authorpacket and parent supplement hashes
in owner. Parent full report/checker reconstruction and unchanged replay
exit0/empty stderr/identical receipt. Finite categories/control limits in
owner; no actual repetition-count census or universal inference from fixtures.
No Lean/code/dependency change. Docs94/diffcheck pass; a copied blank-space
line was fixed before the initial frozen review scope. AuthorAstra10 interval
83→82 includesparent; review chargedaccountwide, not a modelcomparison.

D1 accepted/implemented/focusedverified: n25/mod256 refutes only an
unqualified finite raw-square rule, not the wordguard progression or an
eventual implication. No stronger counterexample claimed. I1 implemented/
focusedverified: explicitB_j bounds and integer-crossing flagtest. I2
implemented/focusedverified: A(r)≥r+1 baseline with finite graph proof.
Q1 unresolved forV: canonical gap labels need a joint supply/constraint,
not just a raw marginal isometry or a tagged-subset upper. Next inquiry
retains real nearest-square selection and actual initialization. Byte full
entropy is equivalent to ordinary digit entropy, not a weaker solved bridge.
Parent extra fixedalgebraic-curve obstruction usesnoπirrationality and gives
no word. Full returns follow with mathematical typography normalized.

### Initial review

> The frozen diff supports the paper-level quadratic reflection and exact initialized isometry, the tagged-subset bound, nonperiodicity of the selected gap byte, equality of the two recurring-language exponential rates, and the absence of a fixed algebraic relation on the raw joint graph. It does not bound total collisions, establish late high-divisibility successes, or complete V/M4. I found one scope overstatement in the raw-square discussion.
>
> Defects
>
> D1 — Finite counterexample presented too broadly. docs/m4-shared-residuals.md:852 and docs/proof-plan.md:1358–1360 can be read as asserting failure of the implication on the prescribed M=16^(2h+1) word-guard progression. The n=25 fixture refutes only the unqualified implication from compatible raw square to canonical realization modulo256. It does not test that guarded progression or any eventual claim. Keep the example, state precisely what it refutes, and say that the raw congruence has not been shown to supply the additional canonical gap condition on the prescribed progression. The parent has agreed to this repair. It was not in the frozen patch I reviewed. This does not affect the exact gap-divisibility equivalence or the other results.
>
> Nonblocking improvements
>
> I1 — Make the one-episode argument explicit. At docs/m4-shared-residuals.md:862, after the first flag at i, put B_j=16^jZ_i. For fixed r and sufficiently late i, B_j−1<W_(i+j)<B_j and W_(i+j)<X_(i+j)<B_j+1 for j≤r. The upper bound follows from X_(i+j)≤16^jX_i and 16^rη_i=o(1). Thus the flag is exactly whether X_(i+j)≥B_j, and once false stays false. This makes the endpoint and the polynomial flag-pattern bound directly checkable.
>
> I2 — State the linear baseline for the next complexity test. At docs/m4-shared-residuals.md:870, nonperiodicity already gives A(r)≥r+1 for the recurring language. If A(k+1)=A(k), each recurring k-word has exactly one recurring right extension. After discarding the finitely many occurrences of nonrecurring (k+1)-words, the sequence follows a deterministic finite graph and is eventually periodic. This makes “superlinear” a concrete next threshold without suggesting that it would prove V.
>
> Open questions
>
> Q1 — Actual selection remains the missing bridge. The tagged bound needs same-label collisions, but equal root blocks can have distinct gap labels. Nothing here forces sufficiently many matches at a useful tag precision, or supplies arbitrarily late gap divisibility on a prescribed word-guard progression. The smallest relevant next investigation is a quantitative bound for the canonical gap labels conditioned on actual equal root blocks, or a direct late-success argument for a prescribed progression. Neither the raw permutation nor the finite fixture evidence addresses that step. This is not acceptance-blocking for the narrower paper checkpoint.
>
> Coverage and limits
>
> I independently reconstructed the denominator loss with the full integer parts, including the q²/(vc)^4 lower bound. I checked the formal dilogarithm identity and convergence at valuation1/2, torsion-log vanishing, the exact reflected-tail split at every nonnegative index, and the divided-difference valuation giving the isometry. I checked the no-wrap tagged lag count, the 8M square-branch equivalence and word guard, the byte decoder and forced runs of15 after a negative increment, and both recurring-word inequalities with r fixed before taking late starts. I also checked the thirteen-row numerator-degree and pole-set argument, and the graph argument’s dominant monomial and descent by preservation of finite rational row rank over Q₂.
>
> This was a read-only review of baselinef3eb3b1932ded131f09d24714bb74e50bce34009 and the five-file patch with SHA25624485fd8c26b22ccad932c8de738e977a84862ff5cc1e0de5e958c834ad3a0eb. I read AGENTS.md, the replacement procedure, and both adversarial guides in full. The guides’ SHA256 values were798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c andc4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b. I inspected the frozen report, checker, receipt, graph supplement, and matching parent replay digest. The replay and documentation checks are caller evidence. I ran no checker, build, probe, or external service. No new kernel declaration is in scope.

### Focused recheck

> Focused recheck complete. D1 is resolved, both improvements are implemented, and no new defects were found. The paper checkpoint is ready to close. V/M4 remains open.
>
> Defects. D1 resolved. The owner section and proof plan now limit the n=25 counterexample to the unqualified finite rule modulo256. The prescribed word-guard progression and any eventual implication are explicitly left unproved. The handoff uses the same scope.
>
> Nonblocking improvements. I1 implemented. The added bounds put the true floor at B_j−1 and make the flag exactly the test X_(i+j)≥B_j, including equality. The strict one-step inequality rules out a return after the flag drops. I2 implemented. The unique-extension argument correctly derives A(r)≥r+1 from nonperiodicity and distinguishes this linear baseline from the full exponential rate needed for V.
>
> Open questions. Q1 remains open without blocking this checkpoint. The tagged count does not bound full collisions, and the raw congruence does not supply arbitrarily late canonical gap-divisibility successes by any argument in the patch.
>
> I verified baselinef3eb3b1932ded131f09d24714bb74e50bce34009 and the revised five-file patch SHA256e878bc4092b06a65526a0987fb134583a6e555b4f6f8466e247322f75028bcc0, compared it against the prior reviewed patch, and applied both adversarial guides read in full during the initial review. The documentation and diff-check passes are caller evidence. I ran no validation, probe, or build, and no new Lean declaration is claimed.


## Finite-precision canonical gap comparison — 2026-11-29

Fresh Sol/Medium actual_gap_model_review completed initial and focused
read-only replacement review against3e260bc132c6f8291c33fa03a3da5063b7bdb3bd.
Initial fivefile scope5deff6e2d04f52ff1a26b4a7de497ddef7eef7065d4661bd2e5bf9ff9b2a5bbd;
finald7a982cade3955c8c2be31b8a137497d1cc0e9af776eb6f5baa10d0c51efe32a,
under `/tmp/pi-m4-gap-model-integration/`. Owner shared-residuals append,
two-adic/CRT pointers, plan and blueprint; unrelated changes excluded.
Both full guides read, hashes in full return. Parent fully read corrected
report/checker/retraction, reconstructed model and both parent supplements,
and replayed unchanged: exit0, empty stderr, identical receipt. Source page6
visually inspected; the source theorem is used only in an explicitly stronger
hypothetical screen, not as a model input or an actual pi lower-complexity
conclusion. Docs94/diffcheck pass. No Lean/code changes or digit census.

Author failure preserved: all initial parity-state alphabet and phase claims
were retracted before acceptance. The byte formula requires previous root
mod8, not parity. An earlier user-facing draft r+3 update was corrected.
An old checker also failed its block fixture because its initial prefix was
incompatible. The corrected report/checker have distinct hashes and receipts;
failed originals remain historical, not evidence. Corrected8-state counts
are only finite candidate evidence, not an accepted alphabet gain. Existing
reviewed two-square decoder and r+1 baseline are unaffected.

No D items. I1 implemented/rechecked: sign and asymptotic scale are relative
to the substituted period; exact tail is not retained. I2 implemented/
rechecked: no-wrap band, sufficient small-support bound and restricted
nested-tag conclusion. Q1 open: obtain an actual second-digit relation with
a quantitative real consumer; the mesh threshold alone gives no word.
Q2 deferred: a checked finite certificate tied to late normal paths would
be needed before accepting the finite candidate. Revisit if it supports an
actual escape lemma; constant-only gain does not justify new formal tooling.
Pointer added to active plan. No unbounded actual complexity gain, full
collision upper or V/M4 result. Full returns follow with typography normalized.

### Initial review

> Verdict. The frozen patch supports both paper screens. The altered rational has the actual quadratic denominators, every first normalized odd pole digit, growing dyadic agreement, and a canonical root with the stated signed error scale. Yet its gap bytes are aperiodic with recurring complexity at most r+63, and its gaps modulo128 have eventual exact period16. This separates those retained hypotheses from a superlinear lower bound. It does not preserve the exact initialized source or its real coupling to pi. On actual collisions, the nested dyadic tags are index congruences, and the missing-word bound pays the same modulus factor as the upper bound. Neither result improves the accepted actual r+1 lower bound, supplies a total collision estimate, or establishes V.
>
> Defects
>
> None found in the scoped paper claims.
>
> Nonblocking improvements
>
> I1 — Clarify the model interface, docs/m4-shared-residuals.md:971–983. Say “the eventual sign and asymptotic scale of the errors relative to the substituted period” instead of “real signed errors.” The lattice adds a rounding term, and the root error’s leading constant depends on alpha. This makes it explicit that the exact real tail is not retained, consistent with the distinction already made for forcing and analytic equality.
>
> I2 — State the exact scope and sufficient support bound, docs/m4-shared-residuals.md:1015–1033. Restate2b<p<4b. For fixed w, an upper bound o_w(p^(1−s)) on total labels along cofinal primes in those windows would contradict omission. Also replace “must use the canonical nearest-square selection” with “must add information about the actual selected floors beyond these nested index congruences.” The argument screens these estimates, not every independent way to establish the needed coincidence count.
>
> Open questions
>
> Q1 — Actual coupling, docs/m4-shared-residuals.md:981–985,1029–1033. The second-digit threshold is an obstruction to this particular small-mesh construction, not a word estimate. A next test would need a specific actual relation carrying the second normalized digits, their logarithmic prime weight, and a real consumer that gives a quantitative count or forces a guarded occurrence. This remains open and does not block acceptance of the screens.
>
> Q2 — Finite alphabet candidate, docs/m4-shared-residuals.md:956–958,1042–1047. The corrected state, phase alignment, and previous-symbol sieve are consistent on source inspection. The no-survivor counts remain caller-replayed finite evidence only. The parity-only alphabet and phase claims stay retracted. If the project later pursues acceptance, a checked finite certificate tied to the late normal-path lemma would separate verification of the enumeration from its use on the actual stream. No A(1)≥4 or A(r)≥r+3 claim is accepted here.
>
> Coverage and limits. I reviewed the exact five-file patch at baseline3e260bc132c6f8291c33fa03a3da5063b7bdb3bd, SHA2565deff6e2d04f52ff1a26b4a7de497ddef7eef7065d4661bd2e5bf9ff9b2a5bbd. I read both guides in full, the Lean adversarial guide at798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c and the strategy/tooling guide atc4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b. I inspected the frozen packet, the caller replay receipt, both supplements, and the supplied image of Bugeaud–Kim Theorem3.1. The published Zeilberger–Zudilin bound is caller-supplied source evidence, not a proof audit or latest-bound claim.
>
> I independently traced the radical and second-digit costs, the signed-error and floor selection, the aligned-block coding and its word-count quantifiers, the even-adjacency and raw-clock arguments, and the tagged lower and upper counts. The model uses neither external approximation theorem. No checker, build, Lean probe, or service call was run by this reviewer.

### Focused recheck

> Focused recheck passed. The final patch resolves I1 and I2 without changing the mathematical claims.
>
> Defects: None remaining.
>
> Improvements: I1 implemented. The model now explicitly preserves the eventual sign and asymptotic error scale relative to alpha. It does not preserve the exact real tail, and the root-error leading constant depends on alpha. I2 implemented. The tag argument now states the no-wrap range2b<p<4b, gives the fixed-word sufficient support bound o_w(p^(1−s)) along cofinal primes, and limits the negative conclusion to what the nested index congruences alone can supply. Each change matches the reviewed reasoning. No new improvements.
>
> Open questions: Q1 remains unresolved. Actual higher-digit constraints and a guarded real consumer are not supplied. Q2 remains deferred. The corrected enumeration is candidate evidence only. No actual complexity lower bound beyondr+1, total collision upper, or V/M4 result is accepted.
>
> I compared the original reviewed patch with the final five-file patch against baseline3e260bc132c6f8291c33fa03a3da5063b7bdb3bd. The final patch SHA256 isd7a982cade3955c8c2be31b8a137497d1cc0e9af776eb6f5baa10d0c51efe32a. The full guides used remain the Lean adversarial guide at798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c and the strategy/tooling guide atc4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b. The documentation and diff checks are caller receipts. I performed no edits, builds, probes, or checker runs.


## Second-prime-digit coherence and finite rational locking — 2026-11-29

Fresh independent Sol/Medium second_consumer_lock_mixed_review completed
read-only initial and focused review at baselinea627d298c76163a6b799ab9fe122483219f3d106.
Eight-file initialscope9b7f97946855acec625ca7bfd3749f8c362e245a915201f8e1f72988ed1f88b1;
final4a7e0556fb648653e5f79fc365743332c370d2fbe5553861d3ee2ef11b5231be,
under `/tmp/pi-m4-second-consumer-integration/`. New RationalLock.lean,
root import, Test appendix, owner and four documentation pointers; unrelated
work excluded. Both full guides read and hashes verified below. Author
actual_second_digit_consumer_astra supplied the paper packet; parent supplied
the generic Lean core, full-root probe and required checks. Parent fully read
and reconstructed the packet and replayed unchanged: exit0, empty stderr,
identical receipt. Frozen report/checker/receipt hashes are in owner.

Generic arithmetic support only: three public theorems retain positive
allowed grids, denominator divisibility and strict edge bounds; zero recovery
also retains coprime endcaps and magnitude<1. Early root full-type/boundary
probe passed before Test extension. Full build7301jobs and Test passed with
three standard-axiom guards, docs94 and diffcheck passed. The Test normalizer
issue Odd3 was solved by ordinary kernel decide, not native_decide. No new
axiom, dependency, unsafe proof or pin change. Source/PNT/carry applications
remain paper results, not claims discharged by the generic Lean assumptions.

No D items. I1 accepted/implemented/focusedverified: fixed-index progression
is not an independent altered-period phase/suffix guard. I2 implemented/
focusedverified: common-period squared-error comparison is uniformly O(1)
on the progression. Q1 remains open for V: a word-sensitive constraint on
the literal initialized zero class is missing. Next test is two adjacent
guarded windows, fixed incoming numerator, one fixed target word, and a
premise incompatible with zero-class avoidance. Reconstructing the actual
heads alone cannot supply that premise. All scope limits retained. Full
returns follow with mathematical typography normalized.

### Initial review

> Verdict. The paper argument establishes conditional rigidity for the quadratic heads: two second-digit bands lock a common-period comparison with bounded squared error, and five bands lock bounded-carry positive roots on a fixed-gap progression. Full small-prime saturation and coprime endcaps force the locked shift to zero. The short-window construction independently shows that, after changing the incoming seed, the same local data and in-window forcing can support any prescribed root word in the stated length range. The Lean exports prove only the finite rational arithmetic. No initialized target hit or V follows.
>
> Defects. None found.
>
> - The second-digit identity has the correct sign. The pole summands reduce to c_a t^a with t=χ(p)2^(-(p−1)/2)≡1 mod p. Squaring gives t≡1−p q_p(2)/2 mod p². The proof uses the whole rational C_l before extracting the canonical digit, so it does not drop its carry. The inherited bounded-cofactor positivity applies uniformly after fixing the cutoff. The congruences preserve numerator primitivity, and small-prime saturation changes the logarithmic denominator by o(i).
> - The adjacent LCM estimate bounds the union of prime supports, not the product of grids. The strict comparisons16/3<2log16 and8/3<log16 therefore give the two locking regimes. The endcap excludes every prime in the initial grid, and the coarse positive range gives the required |v_n|<1. In Lean, RationalLock.lean:36–95 follows exactly that arithmetic structure: difference-denominator divisibility, strict spacing, induction through all finite edges, and an integer common value of magnitude below one. It handles N=0 without pretending there is an edge.
> - For the window lower bound, fixing K first gives one set of primes present in every remaining grid, then PNT and K→∞ give the asserted gcd exponent. In the tangent sweep the integer residual traverses8B+o(1) with o(1) steps, uniformly in the target residue. The terminal fractional margin survives division by16^s and exceeds the root-tail perturbation throughout the window, including the0 andF boundary words.
>
> Nonblocking improvements.
>
> I1 — State the guard scope explicitly in docs/m4-shared-residuals.md:1125. Anchoring the window at an index of a fixed progression is justified, but the sweep does not prove an independent phase or suffix predicate for the altered period at that index. Add that distinction in the existing sentence so the result is not reused as simultaneous arbitrary-word and independent-guard realization. This is a current-scope wording clarification with no new computation needed.
>
> I2 — Carry the error hypothesis into the roadmap summary in docs/proof-plan.md:1403–1405. “Any common-period squared-error comparison” should say “a common-period comparison with uniformly O(1) squared error on the progression.” The detailed proof already has this condition. Stating it at the summary prevents the locking result from being read as covering an arbitrary growing error. Current-scope wording only.
>
> Open questions or missing evidence.
>
> Q1 — Actual zero-class selection remains open at docs/m4-shared-residuals.md:1129–1131 and the V contract in docs/proof-plan.md:568–572. The zero shift preserves all initialized congruences and forcing under hypothetical avoidance. The missing step is a word-sensitive constraint on the literal initialized floor or on its bridge to the actual pi orbit, not another denominator sieve. The smallest next test is to write such a constraint for two adjacent guarded windows with a fixed incoming numerator and one fixed target word, and identify the premise that makes the zero class incompatible with avoidance. This does not block the scoped rigidity result. It does block V/M4.
>
> Coverage and evidence. Read-only review of the exact eight-file patch againsta627d298c76163a6b799ab9fe122483219f3d106, patch SHA2569b7f97946855acec625ca7bfd3749f8c362e245a915201f8e1f72988ed1f88b1. Read AGENTS.md, the replacement-review procedure, and both full guides: lean-adversarial-review-prompt.md at798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c for contracts, proofs and audits, and lean-proof-strategy-and-tooling-review.md atc4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b for route leverage, fixture limits and the remaining obligation. Independently matched the frozen packet hashes and the author and parent replay outputs, and inspected the checker, root probe, full-type and boundary instantiations, and all three exact-output axiom guards. The root probe, full build, Test.lean, whitespace and documentation checks are caller evidence, not independently rerun. The2270 pole identities,134 finite LCM bounds, coprime endcaps and four changed-entry windows corroborate particular cases only. Neither they nor the guarded Lean audits certify the paper application or an actual digit census.

### Focused recheck

> Focused recheck passed. Both wording changes preserve the reviewed claims. The Lean code and audits are unchanged.
>
> Defects. None found.
>
> Nonblocking improvements. I1 and I2 are implemented. docs/m4-shared-residuals.md now distinguishes anchoring a window on a fixed arithmetic progression from satisfying an independent phase or suffix predicate for the altered period. docs/proof-plan.md now states the uniform O(1) squared-error hypothesis on a fixed-gap progression.
>
> Open questions. Q1 remains open and does not block this integration. No word-sensitive constraint excludes avoidance in the initialized zero class. The next test is two adjacent guarded windows with a fixed incoming numerator and one fixed word, looking for a premise that makes zero-class avoidance incompatible with the literal initialized floor. V/M4 remain incomplete.
>
> Coverage. Independently verified baselinea627d298c76163a6b799ab9fe122483219f3d106 and the exact eight-file patch SHA2564a7e0556fb648653e5f79fc365743332c370d2fbe5553861d3ee2ef11b5231be. The patch comparison showed only the two wording changes. Both full guides from the initial review were applied and their hashes reverified. The documentation and whitespace passes, full Lean build, and guarded Test.lean pass remain caller evidence. No checks were rerun in this read-only recheck.


## 2026-11-29 — Two initialized edges and regular gap digits

Baseline29cf6fc1c0f2684033402b09edb3c651192422ba. Fresh independent
Sol/Medium reviewer `/root/regular_gap_pair_mixed_review`, read-only under
the current Codex replacement procedure. Both full subject guides read and
hash-verified: Lean798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c;
strategyc4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b.
Exact task-owned four-file initial scope
`/tmp/pi-m4-regular-gap-integration-pp3c0rzi/scope.patch`,
SHA355c2c4b7e387965e9c1ff0223839f17c2ed2d956313f82b1c7656ebaf6df1d1;
final focused scope `final-scope.patch` in that directory,
SHAe63ae0ca6c2261477e405078ec2dc41c8910ee898caff6d037cc88901d5d1789.
Owner math/source screen plus roadmap/blueprint/log; unrelated dirty work
excluded. No Lean change or new source theorem. Author/checker/receipt
hashes and source HTML caches are in the owner.

Caller full-read/math reconstruction and unchanged exact checker replay
exit0, empty stderr, identical receipt. Docs94 and whitespace pass. One
docs call omitted the existing permitted taskcache and defaultcache was
denied; rerun with UV_CACHE_DIR=/tmp/pi-m4-sol2-uv-cache passed. No permission
change. Prior public Lean checks are not a new verification of these paper
claims. Reviewer inspected definitions, math, source-contract quantifiers
and evidence, but ran no execution checks. Finite fixtures do not prove the
asymptotics. No actual word count/hit or V/M4 acceptance.

Full initial return below, with typography normalized only:

The four-file patch supports a paper-level forcing restriction, with one local mathematical wording defect. The two linear windows force regular-label movement even for artificial avoiding carries. The logarithmic-window bound is at most 56h starts per fixed carry pair and rescaled increment pair. Neither result selects the actual floor or supplies a word visit. V/M4 remain open.

Defects

D1 — Incorrect pole coefficient description, docs/m4-shared-residuals.md:1178. The double pole is called “odd-coefficient,” but all seven beta_s are even. The coefficient is a p-adic unit for the odd prime p, which is the property the proof uses. Replace the phrase with “a unique double pole with p-adic unit coefficient.” The raised-lift detection bound is unaffected.

Nonblocking improvements

I1 — Make the fibre parameters explicit in docs/proof-plan.md:1428–1431. State that 56h is per fixed residue carry pair and fixed rescaled increment pair (Q_i,Q_(i+h)). A fixed pair of unscaled adjacent label differences does not in general give a fixed Q-pair, since the converting units A_(i+h)^2,A_(i+2h)^2 vary with the start. The all-zero pair is unchanged by rescaling. Naming the parameters avoids applying the fixed-scalar polynomial bound to a moving target.

Open questions

Q1 — Can moving comparisons supply a nontrivial match count? docs/m4-shared-residuals.md:1201,1207 and docs/proof-plan.md:1432–1436. A linear enclosure does not by itself give an independent constraint. If its predictions are the quadratic-gap increments of any comparison triple with the same carry residues (d,e), the eliminated scalar equals F(i) identically, even when the entering seeds differ. On the zero-carry fibre, Q_i=D_i survives identically as well. For later work, the smallest decisive test is to write the actual predicted pair as a function of the physical start, split out these same-carry cases, and identify both a nonidentity count and a match lower on the remaining cases. Without that split, a lower bound could count only identities. The current constant-zero route has no cofinal supply, and its unconditional O((log P)^2) dyadic mean rules out the required polynomial-scale count on a positive proportion of primes. This does not block the paper screen.

I read AGENTS.md, the Codex replacement procedure, and both adversarial guides in full and verified the supplied guide and patch hashes. The scoped checkout diff against the saved before-files reproduced 355c2c4b…df1d1 at HEAD 29cf6fc1…22ba. I independently reconstructed the carry elimination, common-pole subtraction, exclusive-pole nonvanishing, interval-LCM estimate, fixed-prime degree bound, omission count, and zero-pair averaging. I checked the relevant cached source statements and confirmed the base-averaged versus fixed-base quantifier mismatch. This was not a full source-proof audit or literature search.

I read the frozen checker and matched its receipt byte-for-byte to the caller replay, with empty captured stderr. Replay execution, docs validation, and git diff --check are caller evidence. I ran no checker, builds, probes, or external services and made no edits. The finite fixtures do not verify asymptotics, and no new Lean theorem or acceptance result is claimed.

Caller dispositions: D1 implemented: odd-coefficient replaced by the exact
p-adic-unit description; focused recheck resolved it. I1 implemented: roadmap
fixes residue carries and rescaled Q pair; fixed unscaled differences are
moving targets, zero unaffected. Q1 unresolved for V but not this paper
screen; owner and roadmap explicitly split same-carry and zero-carry
identities before a nonidentity/match-count test. Next bounded question is
the actual index dependence of independently predicted regular increments;
no lower may count only automatic identities. No advice was dropped.

Full focused return, typography normalized only:

The focused recheck found no remaining defects in the four-file paper patch. The revisions preserve the established bounds and do not claim a word visit or V/M4 progress beyond the paper result.

Defects

D1 resolved. docs/m4-shared-residuals.md:1178 now states the needed fact: the unique double pole has a p-adic unit coefficient. No new defects.

Nonblocking improvements

I1 implemented. docs/proof-plan.md:1428–1431 now fixes both the residue carry pair and the rescaled increment pair for the 56h bound. It correctly distinguishes moving targets from fixed unscaled differences and notes that the zero pair is unaffected. No new improvements.

Open questions

Q1 clarified, still open. docs/m4-shared-residuals.md:1207 and the roadmap now separate same-carry comparisons and the zero-carry identity before seeking a match lower. I verified that the automatic identity concerns the eliminated scalar and does not assert equality of the two raw increments. A nonidentity bound and a sufficient match lower on the remaining cases are still missing. No new questions.

I reviewed final-scope.patch at SHA-256 e63ae0ca…d1789 against the initial patch at HEAD 29cf6fc1…22ba. The checkout comparison matched the substantive text, with only blank-line and hunk-context representation differences. I re-read both full guides and the current replacement procedure and verified both guide hashes. The repeated docs and whitespace validation are caller receipts. I ran no checker, build, or probe and made no edits.

Cycle summary: one wording defect fixed, one improvement implemented, one
open mathematical question retained with a concrete next test. Focused recheck
completed with no remaining defects or new items. Only routine review-status
updates follow the reviewed mathematical patch; no accepted theorem upgrade.


## 2026-11-29 — Moving predictions and sparse regular matches

Baseline7507cdf034111ade48d944e6fa08f421c3371783. Fresh independent
Sol/Medium reviewer `/root/moving_prediction_mixed_review`, read-only under
the current replacement procedure. Both full guides read/hash-verified:
Lean798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c;
strategyc4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b.
Exact initial four-file scope
`/tmp/pi-m4-moving-prediction-integration-wcw42dvc/scope.patch`,
SHAe63c7fb85c285be2a8dab245a5b3bae992e006893fa91d37f78a7d3af1925b72;
final focused scope `final-scope.patch` in that directory,
SHA7e2edd4cdf3e2c8d97cdd4af534df3bd745e6c952ffa72830503b12c5b45d604.
Owner/math, plan, blueprint and log; unrelated work and root's unreviewed
side-screen excluded. No new Lean assertion or external source theorem.
Author/checker/receipt hashes in owner. Parent full packet read and scalar,
lag/nonidentity/sparse-pair reconstruction, unchanged replay exit0, empty
stderr, identical receipt. Docs94 and diffcheck pass. Reviewer independently
reconstructed paper arguments and relevant old pole count; inspected receipt
and caller replay without executing checks. No fixture extrapolation,
π-word census, ordinary word-count upper, match lower, V/M4 acceptance.

Full initial return, typography normalized only:

Independent paper review complete. The four-file patch supports the sparse rational-target bound O(p^(2/3)+sqrt(pD)), the omitted-word upper bound for full raw matches at the critical length, and the finite changed-seed obstruction. None supplies a match lower bound for the initialized source. Universal visitation and M4 remain open.

Defects

None. I reconstructed the scalar cancellation and zero-carry exception, checked the physical endpoints and regularity, and independently recovered the relevant four-class pole count from the residue recurrence. The lag argument handles resonance because a finite pole would generate p distinct poles, while a polynomial of degree below p invariant under a nonzero shift must be constant. The pair count and carry union then give the stated exponents. The CRT test properly keeps the literal quadratic roots fixed and changes the linear initialization.

Nonblocking improvements

I1 — Quantify the annulus control (docs/m4-shared-residuals.md:1320, docs/proof-plan.md:1452). Write x=sqrt(T_i) and delta=x-z. The exact kernel argument is delta+delta²/(2z). If either the exact or root kernel is nonzero, its support forces 0<delta<1, so both tests have at most the same single candidate z=floor(x). Lipschitz continuity gives an O_W(16^(−i)) difference. Replacing x by16^i*pi adds only O_W(16^(−i)i^(−2)), using the periodized root test. Both errors are exponentially small when summed over the physical windows. Record this in the owner and roadmap. The annulus can still help if its exact representation admits a new estimate, but it does not change the observable at the scale of a visitation lower bound. This comparison was checked on paper.

I2 — Clarify what the perturbation isolates (docs/m4-shared-residuals.md:1316). Replace “exact initialization” in the concluding inference with “exact initialization or an equivalent global constraint.” For nonzero eta, the shifted head has limiting normalized period pi+eta, so it cannot retain the global decaying tail for the same pi. The countertest separates finite enclosures from a global source constraint. It does not require a future proof to use the seed explicitly.

Open questions

Q1 — No initialized full-match supply (docs/m4-shared-residuals.md:1308). For each fixed word W, this route needs a lower exceeding O_W(p^((2+s)/3)) along an unbounded prime sequence at the critical length. An initialized p^(1−o(1)) lower would suffice uniformly in the required sense. The recurrence, rounded scalar identities, and finite fixtures do not establish it. This blocks visitation by the match route, not acceptance of the paper upper bound.

Q2 — No usable exact annulus estimate (docs/m4-shared-residuals.md:1320). The smallest discriminating test is one exact Fourier decomposition with its coefficient or completion cost charged, plus an identified initialized source estimate strong enough after that cost to leave a positive main term for a prescribed terminal residue. If the decomposition only returns the existing lacunary root moments, the annulus representation gives no new route to visitation. This is future work, not a defect in the patch.

Coverage and limits. Reviewed baseline7507cdf034111ade48d944e6fa08f421c3371783 and the complete four-file patch SHA-256 e63c7fb85c285be2a8dab245a5b3bae992e006893fa91d37f78a7d3af1925b72. Substantive additions matched the working copies. Read AGENTS.md, the review procedure, and both guides in full, with verified hashes798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c and c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b. Read and hashed the frozen report, checker and receipt. I compared the parent replay to the frozen receipt and confirmed empty recorded stderr. Replay exit status, documentation validation and diff checks are caller evidence. I did not rerun the checker, run Lean, make edits, mutate Git, contact services or delegate. No Lean certification, asymptotic verification by fixtures, digit census, or M4 acceptance is claimed.

Caller dispositions: no defects. I1 implemented in owner and roadmap: exact
annulus/root comparison O_W(16^(−i)), globally Lipschitz periodization and
exponentially small physical-window error. Any useful exact representation
still needs a justified source bound after its full coefficient/completion
cost. I2 implemented: exact initialization OR an equivalent global same-π
constraint; nonzero η cannot keep the global same-π decaying tail. Both
focused-rechecked. Q1 unresolved for V, not paper acceptance: missing actual
full-match lower at critical length; rounded identities cannot supply it.
Q2 unresolved next bounded test: exact signed-annulus Fourier decomposition
and cost, then identify a surviving initialized-source estimate. Reject a
rewrite that only returns the known root moments. No recommendation omitted.

Full focused return, typography normalized only:

Focused recheck complete. Both improvements are implemented correctly. No new or remaining defect was found in the paper checkpoint. The sparse-match results are unchanged, and visitation and M4 remain open.

Defects: None.

Nonblocking improvements: I1 resolved. The exact gap identity and support force a common candidate z=floor(sqrt(T_i)) whenever either kernel contributes. The pointwise O_W(16^(−i)) comparison, global Lipschitz bound for the periodized root test, and exponentially small summed error are valid. I2 resolved. The nonzero seed shift changes the normalized limit to pi+eta, so it cannot preserve the same-pi global decaying tail. No new improvements.

Open questions: Q1 remains open. There is no critical-window full-match lower bound for the initialized source. Q2 remains open. The exact annulus still needs an independently justified source estimate that survives the Fourier or completion cost. The quantitative control proves neither lower bound. No new open questions.

I compared the final four-file scope, SHA-2567e2edd4cdf3e2c8d97cdd4af534df3bd745e6c952ffa72830503b12c5b45d604, with the initial patch and live substantive additions at baseline7507cdf034111ade48d944e6fa08f421c3371783. Both guides previously read in full were verified unchanged by hash. I reapplied the Codex replacement procedure and checked the two arguments on paper. The documentation and whitespace passes are caller receipts. I did not run the checker, build Lean, edit files, or mutate Git.

Cycle summary: no defects, two improvements implemented/focused-rechecked,
two mathematical questions retained with exact next tests. Paper review
complete with no remaining defects; no claim of visitation acceptance.


## 2026-11-29 — Exact annulus completion and primitive shadows

Baselinea907bf8f5b626902f42040d47fcde643e5d4851e. Fresh independent
Sol/Medium reviewer `/root/annulus_shadow_mixed_review`, read-only under
the current replacement procedure. Both full guides read/hash-verified:
Lean798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c;
strategyc4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b.
Exact initial four-file scope `/tmp/pi-m4-annulus-integration-ne5syqpn/scope.patch`,
SHA110f72624eda808eb7f5f014438ad6fcbae0e8168247e7e1f699ce57943f4ed6;
focused `final-scope.patch` SHAee1c19870265ace19cb68ee1b1a0d2102a4d70c4637d7a875fce2026942d1920;
final `final-scope-v2.patch` SHA8a2dd4db9387541c9155993e673a24a9b99ed1656ba1fd497cdc92410a1cbaeb.
All in that integration directory. Scope owner/math, plan, blueprint and log;
unrelated work excluded. Full frozen packet/hashes in owner. Caller read
complete packet, reconstructed analytic and arithmetic contracts, unchanged
exact replay exit0/empty stderr/identical receipt; docs94 and whitespace pass.
No Lean changes or newly executed Lean checks. Finite fixtures do not prove
stationary asymptotics or actual π words. Reviewer independently reconstructed
paper arguments and inspected caller receipts without executing checks.

Full initial return, typography normalized only:

The read-only paper review is complete. The exact annulus expansion, its Omega_(B,W)(sqrt A) absolute cost, and the conditional primitive-shadow transfer are sound. The cost rules out the stated termwise triangle-bound strategy, not signed completion. Neither route supplies an initialized-source estimate or establishes V/M4.

I independently recovered the decreasing-map Jacobian1-u/sqrt(T+u²) and the coefficient(2z/M)hatW(2zh/M) from periodizing the signed gap with its original denominator2z. On the closed h/A band, only j=-1 has a saddle on the cutoff. Its Fresnel factor is e(-1/8)sqrt(8/(At)), and Fourier inversion gives the uniform O_(B,W)(A^(-3/2)) remainder. The amplitude is bounded away from zero by the stated cosine bound. Thus Theta_B(A) frequencies each cost asymp_(B,W)A^(-1/2), unchanged by the unit source phase. The all-frequency replacement error is O(f_i) because sum_h |h||C_h|=O(A²) and M=16A². The signed second saddle returns phaseX/B, not a new source estimate.

Defects

None found in the scoped mathematical claims.

Nonblocking improvements

I1 — State the exact margins separately from the scale comparison. At docs/m4-shared-residuals.md:1382–1384, the root approximation at scale O(16^(-L)/q) gives a shadow with error O(1/q), but the big-O statement alone does not give the strict D/4 predicate at the same anchor. Replace “Equivalently” with “At the same scale,” and make the unrestricted converse explicit. For each fixed q, use V to hit the interval about1/q of radius16^(-L)/(8q) arbitrarily late, so that qt_(i+L)<1/8. Lifting by the integer part yields a primitive a and |qS_(i+L)-16^L a|<1/4. This is a documentation clarification within scope. It also makes clear that the converse does not supply prime-window-restricted anchors.

I2 — Exercise equality in any future revision of the frozen checker. The current check.py rational endpoint fixtures straddle1/4 but never equal it, so replacing < by <= would pass those fixtures. Adding d=±1/4 for a primitive a, both expected false, would distinguish the predicates. Optional later fixture maintenance. No change or replay was performed.

Open questions

Q1 — What estimate uses the actual joint initialization? At docs/m4-shared-residuals.md:1376–1378, the first unsupported implication is from primitive odd phases and available marginal information to a positive signed detector average on arbitrarily late allowed windows. The existing denominator-preserving lattice at lines962ff gives a separating control. Choose an irrational alpha in the cutoff plateau whose hexadecimal digits are only2 and3, and round(16^i alpha)²+f_i on the lattice with numerator increments M rad(Q_i). The mesh is exponentially small, and rounding preserves the exact denominator, the dyadic residue, leading odd pole digits, and the full period of the complementary character. Yet for B=16,b=1, its detector is eventually zero. This is a paper control, not a model of the actual recurrence. Reopening the Fourier route requires a signed estimate using an exact source relation that the control loses, at a margin sufficient for the fixed-H consumer.

Q2 — What places the actual numerator at a permitted anchor? At docs/m4-shared-residuals.md:1380–1384 and docs/proof-plan.md:1467–1473, the residue predicate is exactly the claimed inequality with3 not dividing a. The tail costs qt_(i+L)=O(1/q), and the order computation gives one full coset with mesh3/q in the permitted L shifts. Neither fact selects the initial numerator. The decisive missing evidence is an actual-source bound on the signed distance to one of the two centers for unbounded q, retaining the full reduced denominator and any physical-window restrictions. Without those extra restrictions, the criterion is V-equivalent. This blocks V, not acceptance of the route screen.

I verified the exact four-file diff against its before-snapshots at baselinea907bf8f5b626902f42040d47fcde643e5d4851e, patch SHA-256110f72624eda808eb7f5f014438ad6fcbae0e8168247e7e1f699ce57943f4ed6. I read AGENTS.md, the replacement procedure, and both full guides. The guide hashes matched798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c and c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b. I read the full frozen report, checker and receipts, verified their hashes, and inspected the caller’s matching replay output and empty stderr. The replay exit and documentation checks are caller evidence. I ran no checker, build, Lean probe, usage query, or digit census. The finite fixtures do not verify the asymptotic or actual pi visitation.

Caller dispositions: no defects. I1 implemented: scale comparison is not an
exact predicate equivalence; strict converse has explicit1/8+1/8 margins
and no prime-window conclusion. I2 implemented now in a NEW frozen checker
extension, original preserved: added±1/4 equality cases,252 predicates with
all other counts unchanged, caller exit0/empty stderr. Extension and receipt
hashes in owner. Both focused-rechecked. Q1 remains open for V; its separating
control was reconstructed and added explicitly, retaining exact denominator,
dyadic class, leading prime units and full odd period while losing initialized
forcing/higher data/sameπ period. Q2 remains open next arithmetic test, retaining
complete movingD, permitted shifts and strict margins. No recommendation dropped.

Full focused return, typography normalized only:

Focused read-only recheck complete. I1 and I2 are resolved, and the Q1 separating control is sound. V/M4 remain open.

Defects

None found.

Nonblocking improvements

I1 resolved. The owner and plan distinguish the big-O shadowing scale from the strict predicate at the same anchor. In the unrestricted converse, the orbit interval contributes less than1/8 after rescaling, and qt_(i+L)<1/8 gives the strict1/4 bound. This does not provide prime-window anchors.

I2 resolved. The original checker is unchanged. The extension adds only d=±1/4, where a primitive center gives4|residue-center|=D, so a nonstrict comparison would fail the fixture. The caller’s receipt reports252 predicates rather than180, with all other counts unchanged.

I3 new. In docs/m4-shared-residuals.md:1378, specify that alpha has integer part3. The digit conditions alone bound only the fractional part. With that integer part,3+2/15<=alpha<=3+2/16+3/(16*15), strictly inside the cutoff plateau. This is a wording clarification, not a defect in the construction.

Open questions

Q1 remains open. The lattice control preserves Q_i, leading pole digits, and the dyadic phase because M divides M_0. The complementary character stays primitive, yet the chosen detector vanishes eventually. The control discards exact initialization and does not supply the missing signed estimate for the actual source.

Q2 remains open. The strict predicate and its unrestricted converse are valid. No estimate places the actual numerator near either center for unbounded q with the required permitted shifts. No new open question arose.

I compared the original and final four-file patches at baselinea907bf8f5b626902f42040d47fcde643e5d4851e, verified final patch SHA-256ee1c19870265ace19cb68ee1b1a0d2102a4d70c4637d7a875fce2026942d1920, and checked that the inserted text matched the worktree. The only diff-rendering discrepancy was an interchangeable blank context line in the plan. I applied the replacement procedure and both fully read guides, whose hashes were unchanged. I inspected the extension diff and matching receipt hashes and confirmed empty stderr. Replay exit status and documentation checks are caller evidence. I ran no checker, build, or probe.

Caller disposition of new I3: implemented explicit integer part3 in the
control and obtained final focused recheck. No new mathematical hypothesis.

Full final return, typography normalized only:

Final focused recheck complete. I3 is resolved. The control now explicitly chooses alpha with integer part3. The digit conditions then give3+2/15<=alpha<=3+2/16+3/(16*15), strictly inside the cutoff plateau.

Defects: None found.

Nonblocking improvements: I1 and I2 remain resolved. I3, the missing integer-part specification, is implemented. No new items.

Open questions: Q1, a signed estimate for the actual initialized source, and Q2, actual numerator placement with the full denominator and permitted shifts, both remain open. No V/M4 acceptance.

At baselinea907bf8f5b626902f42040d47fcde643e5d4851e, I verified v2 patch SHA-2568a2dd4db9387541c9155993e673a24a9b99ed1656ba1fd497cdc92410a1cbaeb and confirmed that the I3 wording is the only change from the previously reviewed patch and matches the worktree. The replacement procedure and both fully read guides carried forward at unchanged hashes. Documentation and diff checks are caller evidence. I ran no checker, build, or probe.

Cycle summary: no defects, three improvements implemented/rechecked, two
mathematical questions retained. The optional boundary maintenance was done
within scope. No signed source estimate, target hit or V/M4 acceptance.


## 2026-11-29 — Primitive towers and signed complementary reservoirs

Baseline1f6e85e90053ffe897a8bddc90bef114a9c4b35c. Fresh independent
Sol/Medium reviewer `/root/primitive_reservoir_mixed_review`, read-only under
the current replacement procedure. Both full guides read/hash-verified:
Lean798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c;
strategyc4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b.
Exact initial four-file scope
`/tmp/pi-m4-primitive-source-integration-oge31wb2/scope.patch`,
SHA12b45bb32f2c94406ae23024764df5010b81db3a75098647059fcc50ff9f9668;
focused `final-scope.patch` SHA73fb183c2385ece27915f0b7117dad4a1d0377d23b6a8d53c6d1cfb7199e4906;
final `final-scope-v2.patch` SHA68437507d8ef84f1d58a945efe437ef741c27817f91b750a19dbd5ee9ace2102.
All in that integration directory. Scope owner/math, plan, blueprint and log;
unrelated pendingFrobenius/Catalan work excluded. No new Lean assertion.
Frozen packet/source PDF/page images and full hashes in owner. Caller full
read/reconstruction, primary pp2–3 visual/contract inspection, unchanged
replay exit0/empty stderr/identical JSON. Source theorem proofs not audited
or ported to Lean. Original checker quantitative bsize strengthened in a new
immutable extension; review mass-threshold clarification prompted a second
extension with5 sufficient-threshold fixtures. Full hashes/limits in owner.
Docs94 and whitespace pass; a copied blank-space line was caught and removed
before initial review. Finite fixtures do not verify asymptotics/PNT/Baker
bounds/irrational rotation or π words. Reviewer inspected rather than ran
checks, independently reconstructing paper mathematics and source contracts.

Full initial return, typography normalized only:

Verdict. The paper checkpoint is sound within its stated scope. The exact tower and recoding results, signed reservoir cancellation, and dense suffix are genuine results for the initialized BBP head. Bugeaud’s bounds give fixed-rational separation for that suffix and an exponential lower bound on proxy denominators conditional on a successful matched tower. Neither result places the full sum, so V and M4 remain open.

Defects

None found in the scoped mathematical, source-contract, or status claims.

Nonblocking improvements

I1 — Specify the exact predecessor screen and its pairwise variant. In docs/m4-shared-residuals.md:1491 and the corresponding proof-plan paragraph, the one-tower escape test is exactly ||vW_s||>vL_s^(-kappa) for every integer1<=v<=exp(sqrt(s)), where ||.|| is distance to the nearest integer. Reduction of W_s modulo3 does not affect this equivalence. If using a pair of towers, two failures can have different denominators v_s,v_t. Their product m=v_s v_t necessarily satisfies ||m(W_s-W_t)||<=m(L_s^(-kappa)+L_t^(-kappa)). Ruling out that inequality for all multipliers up to the product of the caps certifies escape at at least one endpoint. For cofinal escape, both indices of the certifying pairs must tend to infinity. State the direct test as the baseline and the pairwise test as a sufficient certificate. This is an exact derivation, not an executed experiment.

I2 — Retain the stronger modulus in the old-prime identity. At docs/m4-shared-residuals.md:1491, the difference between a selected true summand and4q16^i/p is q times an integer by the cited pole congruence. Since3 divides q, the displayed subset identity holds modulo3, not just modulo1. Stating that preserves the primitive phase when the rational complement is retained. It does not supply a signed estimate for the complement.

I3 — Name the threshold the existing mass fixtures test. At docs/m4-shared-residuals.md:1506, the five critical_mass_crossings fixtures cross16^L, not the sufficient recoding threshold12q16^L. The receipt is not incorrect and the asymptotic proof handles the larger threshold. Naming the tested threshold prevents conflation. A literal sufficient-threshold fixture would be optional and would remain finite.

Open questions

Q1 — The actual old phase, and then the joint placement. At docs/m4-shared-residuals.md:1487–1491, no cofinal escape over the specified low-denominator arcs is established. The smallest useful arithmetic result would be an exact direct or pairwise certificate from I1 along unbounded indices using the full signed complement. Eventual confinement would rule out cofinal success of this matched family. Cofinal escape would pass only the necessary screen. The next stronger obligation remains a cofinal strict hit of W_s+U_s near an integer prime to3 at the stated tolerance, with the prior shadow transfer’s permitted shifts. This blocks V, not acceptance of the paper checkpoint.

Coverage and limits

Read AGENTS.md, the current Codex replacement and disposition procedure, and both guides in full. Verified guide hashes798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c and c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b. Reviewed the four-file patch12b45bb32f2c94406ae23024764df5010b81db3a75098647059fcc50ff9f9668 at baseline1f6e85e90053ffe897a8bddc90bef114a9c4b35c, the frozen report and checker, both receipts, and the relevant prior linear denominator and primitive-shadow contracts. I did not use pending Catalan or Frobenius work.

I reconstructed the tower valuations and dilation, recoding grid, signed reservoir bounds and cancellation, suffix expansion, local annihilator, and sparse-anchor control. I inspected both hashed Bugeaud page images directly. Theorem1.2 retains the nonzero-form hypothesis, degree one, fixed first two arguments, final coefficient one, fixed0<eta<1, and B=B_0=s-2 eventually. For t in the stated compact positive interval, h*(48/t)<=log v+O(1), while exact equality forces L/3 divides v. I did not audit the external theorem proofs.

I verified the frozen checksums and compared the parent replay receipt with the frozen receipt. The checker runs, exit statuses, and repository validation remain caller evidence. I ran no checker, Lean build or probe, service, or mutation. The independent review is complete.

Caller dispositions: no defects. I1 implemented owner/plan: direct norm
screen, different failed denominators, product multiplier cap, both indices
unbounded for cofinality. I2 implemented: old-prime share congruence modulo3
with full signed complement retained. I3 implemented: original5 mass tests
identified as16^L crossings; optional sufficient12q16^L tests added in a new
frozen extension, exit0/empty stderr, five additional crossings and all prior
counts unchanged. All focused-rechecked. Q1 unresolved: actual matched old-
phase escape and then full strict primitive placement with permitted shifts.
No marginal suffix density or fixed-target constant is substituted for it.

Full focused return, typography normalized only:

Focused recheck complete. I1–I3 are implemented correctly. No mathematical defect was found under the intended reading.

Defects. None.

Nonblocking improvements.

I1 resolved. The owner and plan now state the exact direct test. If both endpoints fail, multiplying their possibly different denominators gives the stated pairwise near-return inequality. Excluding it through the product cap certifies escape at one endpoint. Letting both endpoints grow makes the certified escapes cofinal.

I2 resolved. Each selected-prime difference is an integer multiple of q, so the identity holds modulo3. The full rational complement remains in the test.

I3 resolved. The owner distinguishes the five original16^L crossings from the five new strict R>12q16^L crossings. The new checker verifies the one-prime overshoot bound and fails if the threshold is not reached. The receipt adds only the new count.

I4 new, notation only. In the owner’s next-test paragraph, the pair product m shadows the earlier head cutoff m=i-h-1 used in k<=m. Rename the pair multiplier to ell and state1<=ell<=exp(sqrt(s)+sqrt(t)) explicitly to exclude zero.

Open questions. Q1 remains unresolved. Cofinal escape of the actual old phase and the stronger joint primitive placement are both unproved. This does not block acceptance of the paper checkpoint.

I compared the exact four-file patch hashes12b45bb32f2c94406ae23024764df5010b81db3a75098647059fcc50ff9f9668 and73fb183c2385ece27915f0b7117dad4a1d0377d23b6a8d53c6d1cfb7199e4906 at unchanged baseline1f6e85e90053ffe897a8bddc90bef114a9c4b35c. I applied the same replacement procedure and both full guides from the initial review, reverified their hashes, and inspected the new checker, receipt and empty stderr. The checker exit status and repository checks are caller evidence. I ran no checker, build, or mutation.

Caller disposition of new I4: pair multiplier renamedell/ℓ, explicit positive
range, old cutoffm unchanged. Final focused recheck obtained.

Full final return, typography normalized only:

Focused recheck complete. The final revision resolves I4 without changing the mathematical bound.

Defects: None found.

Improvements: I1–I4 are resolved. The pair multiplier is now ell, with explicit range1<=ell<=exp(sqrt(s)+sqrt(t)). The old-head cutoff m=i-h-1 is unambiguous. No new items.

Open questions: Q1 remains open. Neither cofinal escape of the actual old phase nor joint primitive placement is established. This does not block the paper checkpoint.

At baseline1f6e85e90053ffe897a8bddc90bef114a9c4b35c, I verified that patch68437507d8ef84f1d58a945efe437ef741c27817f91b750a19dbd5ee9ace2102 differs from the preceding reviewed patch only in the stated notation and quantifier. I applied the same replacement procedure and both previously read full guides, whose hashes are unchanged. Repository validation remains caller evidence. I ran no validation, build, or mutation.

Cycle summary: no defects; four improvements implemented and rechecked,
including optional fixture maintenance. One open mathematical question
retained at its coarse and full placement levels. No positive full phase
estimate, π-word occurrence or V/M4 acceptance.


## Consecutive-anchor and terminal-quotient paper review — 2026-11-29 UTC

Reviewer `/root/coarse_quotient_mixed_review`, fresh GPT-6.2 Sol/Medium,
completed a separate read-only review under the current replacement procedure.
Baseline6d8f8968c5552f432ada794ef78b56f06d32b91d. Exact four-file additions
owner/plan/blueprint/log: initial patch
7c61ce416612875ab422cd9852df4bfe08c478b124e3174d541f9c91b918807f,
focusedb8cdf291584949e6ead1a002081d0baabd4a4e9a372b1ff8bbecec8afa474535,
at `/tmp/pi-m4-coarse-source-integration-w42ktz_z/`. Unrelated work excluded.
Both full guides read and hashes verified: Lean guide798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c;
strategy guidec4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b.
Frozen packet/parent unchanged replay receipts and limitations are in owner.
Caller docs94/diffcheck passed. No Lean changes, builds or kernel claims.

Full initial return, typography normalized only:

Verdict. No blocking mathematical defect found in the frozen four-file paper patch. It establishes uniform broad predecessor escape, exact cancellation of the forcing by the suffix, and a sufficient enlarged-window quotient test. It also shows that even exponentially precise real remainder bounds can leave every low-digit class possible when the initialized numerator congruence is dropped. None of this supplies an actual π hit, matched-anchor escape, or Step 5 V/M4 acceptance.

Defects. None confirmed.

Nonblocking improvements

I1 — docs/m4-shared-residuals.md:1582. Replace “much stronger than ordinary normality” with “a null condition among periods, whereas normality holds almost everywhere.” The measure comparison proves normality cannot imply cofinal linear-window hits. It does not establish the reverse implication. This is a wording change and needs no computational check.

I2 — docs/m4-shared-residuals.md:1604–1612. Make the comparison between the two sufficient enlarged-window tests explicit. The terminal slot gives M|F_i−(3u+1)|≤6/256+o(1). At the same anchor, the depth-L suffix costs M|U_i|=O(L^-3). Their sum is eventually below1/8, so the slot implies the moving-denominator predicate with the same i and a=3u+1. This follows on paper from the displayed bounds and needs no new run.

I3 — docs/m4-shared-residuals.md:1606. Link “the established linear rate” directly to docs/m4-prime-compression.md#the-evaluated-denominator-exponent. This identifies the previously assessed, PNT-dependent paper input used in the exponential interval estimate and avoids implying that the rate was newly proved or checked in Lean.

Open questions

Q1 — docs/m4-shared-residuals.md:1612. The initialized residue is still unplaced. A discriminating next result would constrain the actual correction ρD^(-1) conditional on the literal suffix residue A=LND^(-1), enough to rule out the translated bad set A−E_s on cofinally many windows. A restriction on the correction that still permits all intersections with A−E_s does not by itself prove a hit. The moving-denominator predicate is a valid alternative target. This blocks positive visitation, not acceptance of the limited paper screen.

Q2 — docs/m4-shared-residuals.md:1563,1586. The broad estimate cannot show escape at i=8L−1. Even a single bad anchor per window is consistent with the uniform upper bound, and the enlarged-window result does not recover the old matched-scale necessity. A source-specific estimate at that prescribed endpoint remains necessary for that route.

Coverage and evidence. Reviewed baseline6d8f8968c5552f432ada794ef78b56f06d32b91d and exact patch SHA-2567c61ce416612875ab422cd9852df4bfe08c478b124e3174d541f9c91b918807f. Read AGENTS.md, the replacement procedure, both required guides in full at their supplied hashes, the four-file patch, the complete frozen report and checker, the receipts, and the relevant recurrence and denominator statements. Verified the packet hashes and byte identity of the saved caller replay, whose saved stderr is empty. I did not run the checker, any build or probe, or a digit search.

Independently reconstructed the prime-pole and parity checks, the O(16^rV^4) rational counting and O(1+Lε) spacing bound, the exact suffix cancellation, the changed-seed limitations, the fifth-orbit mesh and recurrence offset, both metric arguments, the suffix-drop scale, and both end slots and their transfer margins. For the remainder estimate, the main term dominates the uniform inclusion–exclusion error in every residue class at the stated interval width. The CRT lift correctly handles the only possible prime lost from D to D', namely3. The separate all-F versus all-5 control also checks by direct algebra. These are paper checks and synthetic controls, not evidence that the actual initialized residue avoids the exceptional set.

Caller dispositions: I1 measure comparison clarified without asserting reverse
implication; I2 same-anchor terminal-to-moving bound and sufficient-only
warning added; I3 direct source link/PNT-dependent paper attribution added.
Q1 actual correlated remainder placement and Q2 matched endpoint escape remain
open. Focused recheck pending; no V/M4 acceptance.

Full focused return, typography normalized only:

Focused recheck complete. No new mathematical defect. I1–I3 are resolved.

I1: The revised wording correctly says cofinal linear-window hits form a null condition while normality holds almost everywhere. It claims no reverse implication.
I2: The same-anchor implication is valid. The terminal slot gives M|F_i−a|≤6/256+o(1), and removing the depth-L suffix adds O(L^-3). The total is eventually below1/8. The enlarged-window tests are sufficient routes to V, not new requirements for V.
I3: The linked section gives the actual reduced denominator rate6T+o(T) at paper level using PNT. Substituting T=2H and dividing by g≤L yields12H+o(H) as stated.

New nonblocking improvement I4. At docs/m4-shared-residuals.md:1604, use “no converse from V is claimed” instead of “not … a consequence of V.” The latter could be read as asserting that the converse has been disproved, while the section only establishes sufficiency.

Still open: Q1, source-specific placement of the actual initialized residue, and Q2, escape at the prescribed matched anchor. No new questions or acceptance claims.

Verified the focused patch hash, confirmed that only the three owner paragraphs changed from the first frozen patch, and verified that both previously read guides are unchanged. No checker, probe, build, or digit search was run.

Caller disposition I4: exact suggested wording applied.

Full final return, typography normalized only:

Defects: None found in the final recheck.

Improvements: I1–I4 are resolved. The final wording makes clear that the enlarged-window tests are sufficient routes to V, not requirements for V, and that no converse is claimed.

Questions: Q1 and Q2 remain open. The actual initialized residue has not been placed outside the exceptional set, and escape at the prescribed matched anchor has not been established. V/M4 remains unproved.

Verified the final patch SHA-256 and confirmed that only the intended sentence changed from the focused patch. No checker, build, or probe was run.

Final mathematical patchf32d5d43e9a86abc69f07c40bef65e3e64dcd6d1e19b194998e59f5a6717e6e2.
Whole cycle: no defects; four improvements implemented and rechecked. Q1
joint initialized remainder placement and Q2 isolated matched escape retained.
No actual hit, new Lean theorem or V/M4 acceptance. Separate review agreement
is not a kernel certificate or measured model-quality gain.


## Short-period shadow and initialized source review — 2026-11-29 UTC

Fresh GPT-6.2 Sol/Medium reviewer `/root/short_phase_mixed_review` completed
separate read-only review and focused recheck, with both full guides at the
same recorded hashes798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c
andc4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b.
Exact four-file scope excludes unrelated work. Baselinec15a81d, initial
scopea09e886b7e159ca792b8836ccadfc5cba7a436b1b603dee205a80cd0e0be8808,
parent metric extension7ae0d7d3b89703afbc0987c442a92a610ba2d99732ec832b14a42423e0c48718,
final focused92b72d806c87d56829f7196df01e08847d1a0ba508e842ec563a5330f3609e15,
at `/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-initialized-remainder-integration-g_euqlz5/`.
Frozen hashes/parent replay and finite limits in owner. Caller docs94,
whitespace and exact unchanged replay pass. No Lean change or new build.

Full initial return, typography normalized only:

Verdict. The updated four-file patch establishes a sound paper reduction. A primitive q=3L shadow tolerates arbitrary additive phases of period r=o(L) over the full L-shift block. Cofinal, arbitrarily late strict placements of the actual initialized BBP complement would therefore imply V. The patch proves no such placement. Both17-primary constructions and the adaptive short-window metric obstruction check out within their stated scope.

Defects. None found.

Nonblocking improvements

I1 — Separate the fixed complement from the union over lifts. At docs/m4-shared-residuals.md:1693, the proposed test writes the scaled residual against z for the chosen C_i, then mentions only3∤z. For a fixed C_i, the scaled test also needs z=Ea, hence E|z. For the union over lifts with3∤E, the primitive tag alone suffices in the full-phase test at line1671. For example, a fixed q(C_i+J_i)=1/E with E=17 gives zero scaled residual at the primitive z=1, but it fails the fixed-representative test at large M. The union can choose a different lift. The earlier equivalence is correct, so this is a clarification for the next investigation. State both tests explicitly and describe the strict1/(4M) bound as sufficient for this route.

Open questions

Q1 — Can the initialized complement meet the joint signed condition cofinally? At docs/m4-shared-residuals.md:1693, neither sparse17-primary exceptions nor the metric result constrains the sign and placement of the actual retained phase. For a candidate anchor family, the smallest discriminating follow-up is to reduce S_(i+L)=P/D and derive what controls the joint integer residual qEP−zMD inside the strict bound ED/4, with3∤z for the union test. Individual finite successes would be fixtures. V needs a cofinal bound with anchors tending to infinity and all shifts permitted. This blocks V and M4 acceptance, not recording the conditional reduction.

Review evidence and limits

I independently reconstructed the geometric character sum over1+3ℤ modulo q. The off-diagonal correlations vanish when L∤m(16^((k−h)r)−1), the finite-interval translation loss is at most2Kr/L even for r∤L, and the L² bound is K^(-1/2). With the chosen K, the fixed-frequency bound is uniform in the primitive numerator and the additive phase. The interior bump and the vanishing circular error give one common shift for the model and the actual recurrence, including targets touching0 or1. I traced the inclusive prefix and indexi+j+1 through BBP/Orbit.lean and the existing late/open interface in BBP/RationalEntry.lean.

I also checked the signed Bézout lift equivalence for3∤E, the four literal17-root classes and preservation of each retained higher pole, the unique full incoming pole at(17^ν−1)/8, and the period-L counterexample. The logarithmic bound on the removed modulus gives no leading conductor saving. For the metric extension, the necessary untagged event has Haar mass E/(2M) under the fixed tail shift, including moduli divisible by3. The divisor-weight bound and geometric sum give O(N_s R_s16^(R_s−L)), which is summable. Borel–Cantelli needs no independence, and the result says nothing about whether π is exceptional.

Scope was baselinec15a81de9f48e9038a05732677a7e2ed78c286b6, the original scope.patch(a09e886b7e159ca792b8836ccadfc5cba7a436b1b603dee205a80cd0e0be8808), and the superseding metric-extension.patch(7ae0d7d3b89703afbc0987c442a92a610ba2d99732ec832b14a42423e0c48718). I read AGENTS.md, the replacement and disposition procedures, both full adversarial guides with matching requested hashes, and the frozen report, checker and receipt. I independently compared the caller’s saved stdout with the frozen receipt and confirmed the saved stderr was empty. Exit zero and documentation validation are caller evidence. I ran no checker, build, Lean probe, external service, or mutation. The checker covers finite exact fixtures only. There is no kernel check of the new paper arguments, actual hit, source estimate, or V/M4 acceptance.

Caller disposition: I1 fixed by distinguishing fixed E-divisiblez from the
union over lifts and marking strict thresholds sufficient. Q1 retained open.

Full focused return, typography normalized only:

Focused recheck complete. I1 is implemented and resolved. I verified the requested patch hash and confirmed that only the next-test paragraph changed from the reviewed metric extension. The fixed-C_i test now requires z=Ea and3∤a. The union test for E=17^ν drops E|z, and translating by qE(S_i−C_i)∈qℤ preserves the primitive tag. The revision also states that the strict thresholds are sufficient, not necessary for V.

Defects: None found.
Improvements: I1 resolved. No new items.
Open questions: Q1 remains unresolved. Cofinal signed primitive placement for the actual initialized complement is still needed for this route to V. It does not block recording the paper reduction.

This was a read-only hash, diff, and mathematical recheck. No checker, build, or probe was run.

Whole cycle: no defects; one clarification implemented and rechecked; one
open initialized joint-placement question. No actual hit or V/M4 acceptance.


## Polynomial prime-power phase consumer — 2026-11-29 UTC

Fresh GPT-6.2 Sol/Medium reviewer `/root/polynomial_phase_mixed_review` read
both full guides at recorded hashes798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c
andc4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b.
Replacement procedure, baselinebddab469e60e4fc5d1755aae4c51b1e0ab00b7f0,
exact four-file task diffbc4d5ce17ad24b0095a9eac2e59640b7698ae1bb728d7c35e61849f09329fed8;
focused122d5c4e1ff8a3d816028e78de8214bc4aa7223c156d34694f71d9308bb48f66,
at `/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-primepower-phase-integration-_05jy09w/`.
Unrelated work excluded. Frozen packet hashes/counts, parent full reconstruction
and unchanged replay exit0/empty stderr/byte-identical in owner. Caller docs94
and whitespace pass; paper-only change, no new Lean build or proof claim.

Full initial return, typography normalized only:

Verdict. The four-file patch establishes a sound paper-level uniform equidistribution result for the stated rational model with polynomially bounded17-primary conductor, and for conductors supported on a fixed finite set of odd primes excluding3. The BBP application is conditional. The source clock supplies admissible conductors, not the cofinal signed primitive placements needed for V/M4.

I independently checked the finite-window proof. The average translation loss is at most B(K−1)/L, and every off-diagonal term is in the next-level supremum with the smaller translate absorbed into the starting offset. At depth d, the product kills the E-phase and the remaining coefficient has3-valuation strictly below n, so the complete orbit sum on1mod3 vanishes. The fixed-support variant adds only a bounded valuation cost. This argument is uniform in the model parameters and does not wrap the original interval. The exponential counterfamily has the advertised model-only scope.

For the source application, the first-pole row has a unique denominator term of maximal17-valuation, so its full phase really has period at least4L. The exact forward split and checked tail bound give the required uniform margin at every j<L. The checked recurrence bridge uses indexi+j+1, and choosing a target subinterval with positive interior margin covers targets touching0 or1.

Defects

None found in the paper result or conditional transfer.

Nonblocking improvements

I1 — Preserve the metric quantifier in the summaries. docs/proof-plan.md:1609, docs/proof-blueprint.md:249, and docs/research-log.md:9175 compress the owner’s metric statement enough to obscure that the anchor sets are fixed independently of the changed period. The proof at docs/m4-shared-residuals.md:1753 permits adaptive choice of E and the lift, not adaptive choice of anchors from an unrestricted search. Retain “for each fixed sequence of deterministic subexponential-size anchor sets” in the summaries. No change to the owner argument is needed.

Open questions and missing evidence

Q1 — Actual signed placement remains open. docs/m4-shared-residuals.md:1749–1757. At the first-pole anchors, the next discriminating source test is an exact integer test with the canonical k, primitive tag, and strict tolerance all retained. For reduced S_(i+L)=P/D, reduce qEP−qkMD modulo3EMD. Its circular integer distance from either EMD or2EMD must satisfy4dist<ED. This is the fixed-lift test. The union-lift test instead reduces qEP modulo3MD, with centers MD,2MD and the same strict tolerance. A caller-run test can distinguish these at individual anchors, but only a cofinal argument would unblock V via this route. I did not run the test.

Coverage and evidence. I reviewed the exact four-file patchbc4d5ce17ad24b0095a9eac2e59640b7698ae1bb728d7c35e61849f09329fed8 against baselinebddab469e60e4fc5d1755aae4c51b1e0ab00b7f0, read both adversarial guides in full at the supplied hashes, and read AGENTS.md, the replacement and disposition procedure, the full frozen report and checker, and the pertinent existing Lean interfaces. I independently checked the packet hashes and compared the saved caller replay with the frozen receipt. They are byte-identical and the saved stderr is empty. The successful execution is caller evidence. I ran no checker, Lean build, or probe. The finite receipts do not establish the asymptotic result or any actual placement, and this patch contains no new Lean proof or tooling adoption.

Caller disposition I1: summaries now retain predetermined anchor sets
independent of changed period, adaptive modulus/lift only. Q1 exact tests
recorded here as an open mathematical obligation, not executed as an actual
π-hit census. No cofinal placement follows. Focused recheck pending.

Full focused return, typography normalized only:

Focused recheck complete. The revised summaries preserve the owner’s metric quantifier without changing the paper result.

Defects: None remaining or new.
Improvements: I1 resolved in the plan, blueprint, and research log. All three now fix the deterministic anchor sets independently of the changed period. The log explicitly limits adaptive choice to E and the lift. No new improvements.
Open questions: Q1 remains open. No actual signed placement was established or tested, so V/M4 remain incomplete. This does not block the paper result.

I verified the focused patch hash122d5c4e1ff8a3d816028e78de8214bc4aa7223c156d34694f71d9308bb48f66 at the same baseline and compared it with the prior reviewed patch. Only the three summary passages changed. Both guide hashes remain unchanged. No checker, build, or source test was run.

Whole cycle: no defects; one summary clarification implemented/rechecked;
actual initialized joint-placement question retained. No actual hit, new
kernel theorem or V/M4 acceptance. Review agreement is not a proof certificate.


## Sourced mixed interval and all-anchor17 denominator — 2026-11-29 UTC

Fresh GPT-6.2 Sol/Medium reviewer `/root/sourced_phase_mixed_review` completed
separate read-only mixed/source review under the replacement procedure.
Both full guides at hashes798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c
andc4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b.
Baseline7f3e9c8dfa75fc09e90c1da192b931940f14f8ee, exactfourfilepatch
58b876616f07b81ce573be030bed116b0fcb031497f88288dc81488816d4fa17,
at `/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-subexponential-phase-integration-i9ekm2y0/`.
Task-owned scope only. Caller full-read/reconstruction and unchanged replay
exit0/empty stderr/identical; docs94/whitespace pass. Source/fixture hashes,
visual pages and evidence limits in owner. No Lean change or newbuild.

Full return, typography normalized only:

Verdict: No blocking defect found in the four-file paper patch. The fixed-base source estimate supports uniform interval hitting for the stated reduced17-conductor range. The exact17-part of the initialized denominator is also established at every anchor. Neither result supplies the signed complementary placement needed for V or M4.

Defects

None found.

Nonblocking improvements

I1 — Make the next residue test concrete (docs/m4-shared-residuals.md:1833). At the first-pole anchor i=(17^ν−1)/8 withν≥2, the next digit should give k_i≡208mod289. The top summand contributes4. The next stratum contributes17 times the T=16 residue12, since its cutoff is floor((17^ν+5)/17^(ν−1))=17 and i is even. Lower strata vanish. This is an unrun hand derivation, not evidence of placement. A later exact check can compare that congruence with the rational prefix on feasible first-pole anchors, then use the residue to reject bounded model numerators on individual scales. It cannot by itself reject the model on all scales.

Open questions

Q1 — Actual cofinal signed placement remains open (docs/m4-shared-residuals.md:1823–1833). The missing object is a cofinal family of actual anchors withi→∞, all shifts allowed, conductor in range, and a witness to the strict terminal inequality with both z≡qk_i modE_i and3∤z. The smallest useful next test is to compute the nearest admissiblez in that fixed congruence class for a specified actual anchor and compare the exact integer residual to E_iD₁/4. This would test the full signed condition at that anchor, not prove cofinality. Q1 blocks V/M4, not acceptance of this paper checkpoint.

Independent review coverage

Visually read the supplied images of printedpp1904–05,1907,1919–20. Corollary2.12 uses the notation and hypotheses inherited from(2.2) and Proposition2.7, with its own wider length bound. Herep=17,g=16,τ=2,G=1,andA=1. After the two differences,E′=17^γ>L eventually, soγ>16, the coefficient is a unit, and the length is exactlyL. Absorbing the offset into that coefficient, including by modular inversion at offset zero, keeps the base fixed at16.

Reconstructed the finite-interval inequality with boundary cost B(K−1)/L at each differencing step. The two3-adic gains killq, while the17-adic conductor loses at most17^(v₁₇(m)+2)K² for each fixed nonzero frequency. The large-conductor bound is therefore uniform over the offset, lags and input phases. The baseline polynomial result covers the remaining reduced conductors, retaining3∤a.

Recomputed the16 top-stratum residues by hand. The row bounds and parity argument also apply atν=0,whereP=1. The exact formula supports the explicit superpolynomial anchor family and shows why the full conductor at exponential-size anchors can lie outside the proved range. Checked the fixed-lift terminal rearrangement and the i+j+1 recurrence index against RationalEntry.lean. The prescribed-unit countermodel matches one digit of the actual lift, not the actual lift. The nested metric bound is valid for deterministic anchor sets in the changed-period model and says nothing about the fixed periodπ.

ReviewedAGENTS.md,the replacement and disposition procedure,and both guides in full. Verified the two guide hashes,the source PDF and image hashes,the four-file patch hash58b876616f07b81ce573be030bed116b0fcb031497f88288dc81488816d4fa17,and baseline7f3e9c8dfa75fc09e90c1da192b931940f14f8ee. Read the frozen report,checker and receipt. Independently confirmed the saved caller replay matches the frozen receipt byte for byte and that saved stderr is empty. The exit status and executed fixture counts are caller evidence. I ran no checker,build,Lean probe,or digit census. This was a source-contract and application review,not an audit of the full published proof or a Lean verification of the new mathematics.

Caller dispositions: I1 deferred to a separate bounded higher-stratum
investigation, not added as an accepted new lemma or run as a π-hit census
in this checkpoint. The current source bound and exact denominator require
no second-digit premise; the review explicitly marks it nonblocking and
unrun. Q1 retained open; no cofinal signed estimate or V/M4 acceptance.
No substantive repair was needed, hence no focused code/math recheck.
Whole cycle: no defects, one reasoned deferred follow-up, one open actual
placement question. Source-contract/application review is not full source
proof audit, kernel verification or a measured reviewer-quality gain.


## Actual17 coherence and primitive separation — 2026-11-29 UTC

Fresh GPT-6.2 Sol/Medium reviewer `/root/coherent17_phase_mixed_review` read
both full guides at hashes798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c
andc4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b,
under the replacement procedure. Baseline d429fa51fc0e918a16dc8b911dddea93b40640a1;
initialfourfilepatch83c7f88d3e058ef7091cece0c1897729c16ebbd7d1d242b3391e5a81f8c01ad1;
focusedfa627144bc3f3c365db6b5d2632a262dd8e2d882b9a712da9d6cd671166d8497;
final18b91c08b232575e85e40d04c7cfef01ead2d95c0d2e8d0aef4ad4f07e9d289c,
at `/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-higher17-integration-lz9jpby5/`.
Unrelated work excluded. Parent full-read/reconstruction/unchanged replay
exit0/empty stderr/identical, fixture extension all earlier lines unchanged.
Hashes/finite counts/limits in owner. Docs94/whitespace pass. NoLean change.

Full initial return, typography normalized only:

Verdict. The four-file patch supports the stated paper result. For the initialized first-pole BBP family, the normalized17-primary residues are coherent, the successive difference has exact valuationν, and the second truncation is208mod289. At the stated word clocks this excludes small primitive numerators on a density-one set for each fixed subexponential threshold. The1/3 limsup lower bound is optimal under coherence, but the actual BBP limsup is not identified. Neither model coverage nor actual visitation follows.

Defects

None found in the scoped mathematical argument or its separation from M4 acceptance.

I independently reconstructed the denominator pairing d→17d, including its endpoint d=E and the three old unpaired terms. The paired weight exponent changes by2(E−d), whose divisibility gives the needed extra17-power after multiplication by E/d. The unpaired terms contribute+2E mod17E in the old sum, giving the negative sign in the difference. A hand check at i=2 gave K₁≡4+17(2−7+2)=242mod289, hence K₂≡208mod289. The later canonical residues stabilize each fixed truncation, so the inverse-limit unit and its sharp congruence follow without assigning that unit a source closed form.

For the primitive bound, the minimum is over all integer lifts with3∤c, not the least unrestricted residue. For every n≥0 and h≥1,E_n|E_(n+h) and q_(n+h)=3^h q_n. The difference of the two selected lifts after scaling is a nonzero multiple of E_n because it is nonzero mod3. The density argument correctly fixes the threshold sequence, then fixes a finite gap bound H and uses L_(n+h)≤3^H L_n. The adjacent-scale bound gives exponent1/3 even if the large member of the pair is always the later one. In the sharpness model,c_n/E_n→0 and c_(n+1)/E_n→1, so the eventual minimum is exactly c_n. In the sparse model the multiplicative order gives compatible truncations on unbounded moduli, and the fixed lift stays near zero throughout the full shift window. The artificial integer lifts retain the sharp difference law but do not retain the BBP row formula.

Nonblocking improvements

I1 — Qualify sharpness in the summaries. docs/proof-plan.md:1631–1634 and docs/proof-blueprint.md:271–274 say “giving sharp limsup exponent1/3.” The owner at docs/m4-shared-residuals.md:1892–1898 proves a lower bound for the actual source and equality in an altered coherent model. Say “a limsup lower bound of1/3, optimal under coherence alone.” Likewise, at docs/research-log.md:9212–9213, name the preserved finite jet and normalized difference congruence rather than “exact losses of the initialized forcing.” The smallest check is textual comparison with the owner. No mathematical change is needed.

I2 — Make “changed unit” literal if intended. docs/m4-shared-residuals.md:1896–1898 constructs models without the actual row formula. Those constructions do not need a proof that the resulting limit differs from the actual K∞. If “changed unit” is intended to assert literal inequality, choose n₀ with17^(s+1)|E_(n₀) and choose the initial lift to agree through17^s but disagree at the next digit. The smallest check is that the initial congruence, primitivity, and compatibility still hold. This is an unrun clarification, not a gap in the countermodel.

Open questions

Q1 — Omission to small numerator. docs/m4-shared-residuals.md:1900–1902 correctly identifies this as the first unsupported implication. As a discriminating model test, choose a primitive c near qE/15, respecting a prescribed finite jet. The phase then shadows the fixed point1/15 of multiplication by16 over allL shifts, but dist(q/15,ℤ)≥1/5 makes the least primitive lift large. This is a paper test proposal for the modeled implication, not evidence about the actual unit. A usable actual implication would need more source information than B_n alone.

Q2 — Signed placement still has to occur at eligible arbitrarily late anchors. docs/m4-shared-residuals.md:1821–1827,1900 keeps the other prime components and allL forward kicks. The smallest exact placement test remains |qEP−zMD|<ED/4 for the actual reduced S_(i+L)=P/D, withz≡qk modE and3∤z. A finite hit would calibrate that test, not establish cofinality. If a later coverage result holds only on density-one scales, placement must be shown on compatible scales. The consumer still needs every eligible interval and every late threshold, with recurrence indexi+j+1. V and M4 remain open.

Coverage and evidence limits

I read AGENTS.md, the replacement and disposition procedure, both guides in full, the exact patch, the frozen report and checker, and the relevant prior placement and Lean consumer statements. Verified baselined429fa51fc0e918a16dc8b911dddea93b40640a1, scopeSHA-25683c7f88d3e058ef7091cece0c1897729c16ebbd7d1d242b3391e5a81f8c01ad1, Lean guide798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c, strategy guidec4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b, and the frozen file hashes. The saved caller replay is byte-identical to the receipt and its stderr file is empty. Exit zero and docs validation are caller evidence. The three rational prefixes, four adjacent modular pairs, and six synthetic scales with15 pairs are finite arithmetic checks. I ran no checker, build, Lean probe, or digit census and made no edits.

Caller initial dispositions: I1 summaries qualify actual lower vs model
optimality; I2 next-digit disagreement made literal and checked on fixture.
Q1 single-scale model test executed with fixedpoint1/5 instead of1/15,
preserving the finite jet and large primitive numerator, but not full across-
scale/source coherence. Q1 actual global bridge and Q2 signed placement remain
open. Focused review obtained for new model proof and all changes.

Full focused return, typography normalized only:

Focused verdict. The new single-scale countermodel is sound. It shows that a large primitive numerator and any fixed finite actual jet do not by themselves give coverage. It does not impose the actual across-scale coherence or the BBP row formula.

Defects

None found. Rounding within the progressionc≡qu modR, then addingR if3|c, gives the advertised error bound and primitive tag. Since5∤q, the centerqE/5 is at leastE/5 fromEℤ, so even the unrestricted minimum is at leastE/5−(2R+1), henceE/6 eventually. On the circle,16^j/5≡1/5mod1, and the error over every0≤j<L is at most(2R+1)/(16q). Thus the entire block misses(1/2,3/4) for all sufficiently large scales in the construction.

Nonblocking improvements

I1 — Mathematical distinction verified. The plan,blueprint,andlog now distinguish the actual limsup lower bound from optimality under coherence alone. The plan and blueprint still need “and giving a limsup lower bound” to avoid grammatically suggesting that the lower bound is excluded. A textual check suffices.

I2 — Verified implemented. Choosingu′ with a different next digit, starting with17^(s+1)|E_(n₀), and arranging the primitive tag by adding a multiple of17^(s+1) preserves both models and forces literal inequality of their limit units with the actual one. The fixture’s synthetic initial residue is3676mod4913 by hand, distinct from the supplied actual786mod4913.

I3 — Name the orbit at the open bridge. In docs/m4-shared-residuals.md under “Limits of the inference,” “an omitted word in the actual orbit” can be read as an omission byπ itself. If the intended next bridge is model coverage, say “an omitted word in the mixed model using the actual initialized numerators.” Signed placement transfers coverage toπ only afterward.

Open questions

Q1 remains open for the actual coherent family. The new paragraph resolves the single-scale model test only. An omission-to-small-numerator implication using the actual across-scale coherence and initialized BBP coefficients is still missing.
Q2 remains open. No actual signed complementary placement at suitable arbitrarily late anchors was shown. The condition still retains all forward kicks and thei+j+1 recurrence index. V and M4 remain open.

I verified focused patchSHA-256fa627144bc3f3c365db6b5d2632a262dd8e2d882b9a712da9d6cd671166d8497 and the two extension hashes, read the checker and receipt, and checked the new argument by hand under the same two guides. Exit zero is caller evidence. The four new fixtures bound all shifts through the maximum-shift inequality, with noπdigitcensus or actual hit. I ran no checker, build, or probe and made no edits.

Caller focused dispositions: residual I1 grammar fixed, new I3 names the
initialized-k mixed model before the later signed transfer. I2 remains
implemented. Final textual recheck requested; no new mathematical premise.
Earlier sourced-phase reviewI1's208mod289 proposal now proved/tested and
independently reviewed in this separate cycle. Noactualhit orV/M4acceptance.

Full final return, typography normalized only:

Final recheck passed. I verified final patchSHA-25618b91c08b232575e85e40d04c7cfef01ead2d95c0d2e8d0aef4ad4f07e9d289c and confirmed that only the three stated wording changes differ from the focused patch.

Defects: None found.
Improvements: I1,I2,andI3 are resolved. The summaries correctly state a limsup lower bound optimal under coherence alone. The altered units differ at the next digit. The owner now identifies the omission as a property of the mixed models carrying the initialized numerators.
Open questions: Q1 remains open for the actual coherent family. Q2 remains open for signed placement at arbitrarily late eligible anchors. Neither model coverage nor V/M4 is established.

This was a read-only textual recheck under both previously verified guides. I ran no checker, build, or probe.

Whole cycle: no defects; three improvements implemented/rechecked; a model
question tested negatively at single scales, with actual coherent coverage
and signed placement still open. No kernel theorem or V/M4acceptance.


## Second-block experiment retrospective — 2026-11-29 UTC

Fresh GPT-6.2 Sol/Medium reviewer `/root/second_block_retrospective_review`
completed separate read-only review and required focused correction check.
Baselineff1c39ad04ea95405fbeac77e8c03bfc397aab6b. One new retrospective file;
initialpatch8257041d3ec11672e85aa3e3bc7571bdf20714944f3c57e6f1ba5f0fc44075dc;
focused3bde6bff83d6106f3621bf387edbab3799567ea95f4db497444ace93524d8b61,
at `/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-second-block-closeout-zyycla35/`.
Both full guides read at hashes798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c
andc4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b.
No new mathematics or Lean change. Caller explicitly checked the new untracked
Markdown links/anchors/whitespace before staging; full tracked docscheck follows.
Unrelated work excluded. Review assesses faithful outcomes/accounting, not a
fresh audit of all prior mathematics or builds.

Full initial return, typography normalized only:

Verdict: The retrospective accurately records an active checkpoint at23 of25 additional points used. It distinguishes kernel-checked support, conditional paper results, and finite evidence, and it does not claim an actual hit or M4 acceptance. One mathematical wording defect needs correction before publication.

Defects

D1 — Countermodel scope, lines62–63. “Match the actual first-pole unit” can imply agreement with the full canonical17-primary numerator or coherent unit. The construction in docs/m4-shared-residuals.md:1831 matches onlyk≡4mod17, one canonical digit. The source review explicitly makes that distinction. Replace the phrase with “match the actual first-pole numerator modulo17.” This is a current-scope wording fix, not a change to the countermodel.

Nonblocking improvements

I1 — Interface between the two open steps, lines95–102. State explicitly that the coherent first-pole family has exponential conductors outside the proved uniform covering range. The owner’s limits at lines1900–1902 make this separation explicit. Naming it here prevents a reader from assuming that signed placement alone is sufficient on those particular scales. A textual comparison with the owner suffices.

Open questions

Q1 — Initialized model coverage, lines95–100. The fixed-jet countermodel separates large primitive numerator from covering at individual scales. It does not settle whether an omitted target is compatible with actual growing coherence and the BBP row formula. The next useful screen is a fixed target with constraints imposed across actual scales, rather than another single-scale numerator bound. This is open for the route and does not block the retrospective.
Q2 — Cofinal signed placement, lines101–102. Even with coverage on a specified scale family, the actual fixed-lift inequality must hold at compatible, arbitrarily late anchors with every forward kick retained. The smallest calibration is the exact nearest admissible lift at a specified eligible anchor. A finite success would not establish cofinality. This blocks the route toV andM4, not the checkpoint.

Coverage: I readAGENTS.md,the replacement and disposition procedure,both full adversarial guides,the exact one-file patch,and the relevant owner,handoff,log,and continuation-review sections. Both guide hashes matched. I independently reproduced the proposed file’s patchSHA-2568257041d3ec11672e85aa3e3bc7571bdf20714944f3c57e6f1ba5f0fc44075dc and verified that localHEAD and the upstream tracking ref matched baselineff1c39ad04ea95405fbeac77e8c03bfc397aab6b. NoLean files changed after29cf6fc. I checked the budget arithmetic against the recorded baselines and corroborating checkpoint. The precise meter timestamp,live remote verification,7,301-job build,andTest.lean pass are caller or prior-review evidence,not independent reruns. I made no edits,ran no builds or probes,and made no service calls.

Caller dispositions: D1 one-digit agreement stated explicitly, I1 exponential
coherent family separated from currently proved covering range. Q1 actual
modelcoverage and Q2 compatible cofinal signedplacement retained open.

Full focused return, typography normalized only:

Focused recheck passed. No defects remain in the retrospective.

D1 resolved. The countermodel now claims agreement with one canonical digit modulo17,not with the full initialized unit.
I1 implemented. The retrospective now states that the coherent exponential-conductor family lies outside the proved uniform covering range. It correctly requires both new model coverage and cofinal signed placement on compatible scales.
Q1 andQ2 remain open. Neither initialized model coverage nor actual cofinal signed placement is established. This does not block the retrospective.

I verified focused patchSHA-2563bde6bff83d6106f3621bf387edbab3799567ea95f4db497444ace93524d8b61 against the checkout and confirmed that only the two specified passages changed. Both previously read guides still match their hashes. This was a read-only textual recheck with no builds,probes,or service calls.

Whole cycle: one wording defect corrected and rechecked, one improvement
implemented/rechecked, two open research questions retained. Resourcecloseout
metadata will be added only after a fresh reading reaches the saved guard.
No full-block kernel rerun, new actual hit or V/M4acceptance is inferred.


## Necessary anchor height and resource closeout — 2026-11-29 UTC

Fresh GPT-6.2 Sol/Medium reviewer `/root/anchor_height_closeout_review`
completed the required review of the already-written final calibration and
factual resourceguard accounting. Newresearch had stopped at09:02:18Z72%.
Baselineff1c39ad04ea95405fbeac77e8c03bfc397aab6b; exact5filepatch
f87156e06e4913c32a2df3e71a1e05633033bf11ef46fdeee5a9588654c3b992;
focused a3a6d60972e51fde36a753d40bb48644b052d89f0889316e99ac6dad1683b2c1,
at `/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-anchor-height-integration-ir1rp7vn/`.
Bothfullguidesread/verified at798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c
andc4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b.
Primarysourcepage1andhashesverifiedvisually; nofullpublishedproofaudit.
Caller docs94/diffcheck and explicitnewretrospectivechecks pass. NoLeanchange,
newbuild, actualhitfixture or digitcensus. Unrelatedwork excluded.

Full initial return, typography normalized only:

Verdict. The five-file calibration and resource closeout pass read-only review. On every unbounded family of successful actual relaxed shadows with logE=o(L), the stated rational-approximation hypothesis forces liminf i/L≥1/(μ−1). The primary source supports μ=8, giving1/7. With the previously assessed actual denominator asymptotic, subtracting any k/E leaves a reduced odd denominator d with liminf(log d)/L≥48/7. This is a necessary condition for the shadow route. It supplies no hit, coverage gain, or restriction on unrestricted V or on an auxiliary prefix cutoff.

Defects: None. Dividing the relaxed predicate byQ=qE16^i cancelsE in the error bound. The tail contributes qt_(i+L)=O(1/L) uniformly fori≥0, so the strict comparison holds eventually. Printedpage1 states the lower bound for all integersp,Q with sufficiently largeQ, with no coprimality assumption, and its positive epsilon allows the coarser exponent8. The logarithmic inequality has the stated coefficients. For the denominator step, the odd part of the denominator ofx+k/E divideslcm(d,E), and multiplying the original head by16^(−L) preserves its odd denominator. Using6−δ before taking the liminf avoids assumingi/L is bounded. The guard accounting also matches the supplied snapshot:24of25additionalpoints and28of60originaltrialpointsused. Neither ceiling is claimed exhausted.

Nonblocking improvements: I1. In the retrospective, replace “anchors of linear size” with “anchors at least linear in the shift length.” In the research log, replace “liminf logarithmic cost≥48L/7” with the normalized statementliminf(log d)/L≥48/7. These summary-only repairs avoid implying an upper bound oni/L or an eventual pointwise inequality at the limiting constant. The owner,plan,andblueprint already state the normalized result correctly.

Open questions: None blocking this calibration or closeout. The omitted-word/model-coverage implication and cofinal signed placement remain open and are not resolved by this review.

I readAGENTS.md,the replacement and disposition procedure,and both full adversarial guides. I verified their hashes,the source-packet hashes,and the exact five-file patch hash against the saved before copies. LocalHEAD and the tracking ref matchedff1c39ad04ea95405fbeac77e8c03bfc397aab6b. I visually read the primary definition and bound on printedpage1 and traced the paper application to the surrounding shadow predicate and denominator result. I did not audit the full published proof,rerun earlier reviews,run a build or checker,query the meter,or verify remote publication. The docs-check result,meter freshness,and earlier review dispositions are caller evidence.

CallerdispositionI1: anchors “atleastlinear” andnormalizedliminfstatement
fixed. Requiredfocusedrecheck obtained; openmodelcoverage/signedplacement
questions retained. No newmathematics startedafterresourceguard.

Full focused return, typography normalized only:

Focused read-only recheck complete. No defects or acceptance-blocking questions remain. I1 is implemented. The retrospective now states a lower bound on anchor growth without implying an upper bound,and the research log gives the normalizedliminf(log d)/L≥48/7.

I verified that the five-file working diff matches the supplied focused patch and that only those two summary lines changed. Both guide hashes were unchanged. No builds,probes,metering,or publication checks were run. The calibration review is complete. M4 remains open.

Wholecycle: nodefects; onesummaryclarificationimplemented/rechecked. Necessary
anchor/heightcalibrationonly, nocoveringoractualhitgain/V/M4acceptance.
Postcommitnecessityreview ofpapercycles foundeachretainedsourcehypothesis,
consumerlimitandreceiptnecessary; noadditionalprooflayersorcleanupchange.
GitdiffverifiednoLean/pinchangesafter29cf6fc, soitspriorbuild/Testreceipts
remainattributedtothatcheckpoint, notanewrun. Finaldocs/newfile/indexscope
andpublicationchecksfollowthisrecord.


## Retrospective process reflection completion — 2026-11-29

User-requested documentation maintenance; no proof research resumed and no
historical budget accounting changed. Baseline d24bf6b54f616fda416addc74338b0aceffdd299.
Only retrospective additions and its heading rename reviewed: initial patch
8a935b6d8d365711e7461ea8aee063ffcdc1df2aaf258170af63d1b9ca8fdba5;
focused9629c50075fe54ae733e3850af3987157161588c8fe42debe66f104ed8ec4e42,
at `/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-retro-completion-saqv80bm/`.
Fresh GPT-6.2 Sol/Medium reviewer `/root/retrospective_process_completion_review`
read both full guides at hashes798c3cc974c5296453f510ea9264aa8b5d17c813c8dc217a430de9b68b7d667c
andc4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b,
under the current replacement procedure. Caller docs95/diffcheck pass;
no Lean change or new build. Parent pre-review meter18:17:32Z was nonstale,
schema1/exit0, same account/window,72%, credits unchanged; this maintenance
snapshot does not replace the experiment's historical closeout readings.
Unrelated dirty files and the editor swap file are excluded and preserved.

Full review return:

Review passed. The one-file edit adds the requested reflection on what worked, what was harder, and what to change. The recommendations are proposals for future work, not new stopping rules or authorization to resume research. The historical budget closeout and incomplete M4 status remain intact.

Defects: None.

Nonblocking improvements: I1 — In “Make the live summary easier to assess,” replace “Compare progress per allowance” with “Track discharged obligations and useful eliminations alongside allowance checkpoints.” The account-wide, rounded meter cannot attribute cost to individual routes. Reporting the two together preserves the useful signal without implying a controlled efficiency comparison.

Open questions: None introduced by the edit. Initialized model coverage and cofinal signed placement on compatible scales remain open. Neither blocks acceptance of the retrospective.

I read both adversarial guides and verified their hashes, verified the frozen patch hash, matched the baseline snapshot to HEAD and the patch changes to the working file, and checked the relevant owner, log, handoff, prior review, and persistence text. The documentation checks, live meter reading, and prior Lean checks are caller or historical evidence. I made no edits and ran no builds, probes, or service calls.

Caller disposition: I1 adopted, with explicit qualitative block-level wording
and no route/model-efficiency measurement. Focused recheck requested. No new
acceptance-blocking question or mathematical result. M4 remains incomplete.

Full focused return:

Focused recheck passed. I1 is resolved. The fifth bullet now treats allowance checkpoints as context for a qualitative block assessment and expressly rules out measuring route or model efficiency.

Defects: None. Nonblocking improvements: I1 implemented, none new. Open questions: None introduced. The existing mathematical obligations remain open.

I verified that the focused patch reconstructs the exact working file, that only the fifth bullet differs from the initial reviewed patch, and that both guide hashes are unchanged. No builds, probes, or usage reads were run.

Whole cycle: no defects; one nonblocking clarification implemented and
rechecked; no new research or changed acceptance/budget rule. Post-change
necessity check retained all four user-requested reflection sections and
concrete recommendations. Docs95 and whitespace checks passed; no Lean tests
needed for this prose-only edit. Final staged scope and publication follow.


## M4-P1 process experiment configuration — 2026-11-29

User-authorized process maintenance; proof research and the closed block were
not resumed. Separate Codex reviewer `/root/m4_process_trial_review` (inherited
model) read the full strategy/tooling guide at
c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b and the
replacement/disposition procedure. No new mathematical argument required the
proof guide. Baseline866588389f347805c96e2bb8b9d4acd7aa71861a. Initial5-file
patch7319a2c00b0cef03f926d4de68394326736033c168753a4819f6ec07a01d299f.
The user then clarified that expected usefulness and total cost must be weighed
together, favoring a costlier materially more effective affordable test.
Final7-file working patch91156e78169c7e7c1429522513a3ef0a9006b81091e4d1598339cdf163d742ee;
HEAD selective patch1370c141c9431f5aa04a3eac92f129207a5ce47f93c3422cd8910019bc6bb2f9,
at `/var/folders/8b/r9w5pnjx1gn916hsffq3dqg00000gn/T/pi-m4-process-trial-1ch1uqui/`.
Before snapshots preserve pre-existing dirty work; the same owned transforms
are applied to HEAD so the unrelated saved Sol prompt, usage instructions and
handoff history are not published. No prospective cycle has run. Caller38
existing unit tests, docs95 and whitespace pass. Meter18:31:02Z same account/
window72%, credits unchanged; this setup snapshot does not rewrite historical
experiment accounting. No Lean, toolchain or theorem-contract change.

Full initial return, typography normalized only:

Verdict: suitable to pilot. The five-file patch against baseline866588389f347805c96e2bb8b9d4acd7aa71861a operationalizes all five retrospective recommendations without resuming research, renewing allowance, changingV, or weakening acceptance. It establishes a prospective protocol, not evidence that the process works.

Defects: None identified.

Nonblocking improvements: I1 — Minor readability repair, current task. docs/proof-workflow.md:85,106,114–115 contains joined text:on2026-11-29,at24of25,cycle1/2/3,andfor6–12. Add ordinary spaces. This improves readability at negligible cost; it does not affect protocol meaning. Finding and repair confidence: high.

Open questions or missing evidence: Q1 — Prospective usefulness remains unknown; nonblocking for setup. docs/proof-workflow.md:151–172. No cycle has run, so effectiveness, reporting burden, and clarity gains are unmeasured. At the next authorized observation window, assess all consecutive receipts, including unsuccessful or interrupted cycles, against the stated useful-decision and overhead criteria. If all cycles are inconclusive without useful learning, the existing inconclusive/revise/drop choices correctly prevent claiming demonstrated benefit. This is later trial evaluation, not a requirement to resume research now. Confidence in this evidence limit: high.

Coverage supporting the verdict:
Missing implication,consumer,openpremises,andpossibleresultinterpretations:lines120–126.
Early initialization/countermodel,complement,scale,andanchorchecks:lines122–131.
Auxiliary-work reassessment and changed questions without ending the milestone:lines135–145.
Justified formalization consumer and early root-interface probe:lines128–131.
Compact records,learning-firstupdates,usefuleliminations,andallowancecontext:lines114–116and135–147.
Consecutive sampling,interruptionhandling,boundedevaluation,qualitativeadoptioncriteria,confounds,androllbackareexplicit. Threecyclesendtheobservationwindow,notauthorizedresearch. Countsalonecannotpasstheevaluation.
The simplest alternative is the existing workflow/meta-plan. The patch adds a discoverable,boundedapplicationofexistingprinciplesratherthannewtoolingoraseparateledger. Its expected benefit is plausible but unmeasured;Q1 owns the pilot decision.

Verification: independently read the exact patch and verifiedSHA-2567319a2c00b0cef03f926d4de68394326736033c168753a4819f6ec07a01d299f; readAGENTS.md,the complete review procedure,the complete strategy/tooling guide with verifiedSHA-256c4a04d75a297c6ec361d31ab11e465e3c3e74a6c89eb590bddb03d95c243ad3b,the dated retrospective,and relevant workflow/meta-plan sections. No substantive new mathematical argument was present,so the proof guide was not required. Unit-test,documentation-check,whitespace-check,andusage results remain caller receipts;I did not rerun them. No edits,Gitmutations,builds,probes,services,ordelegationwereperformed. Excludedpre-existingchangesandtheeventualstaged/committedscopewerenotcertifiedbythisreview.

Caller disposition: I1 spacing fixed. Q1 remains future empirical evaluation,
not an acceptance blocker or research authorization. User clarification was
incorporated across instructions, protocol, meta-plan and retrospective before
focused review; no cheapest-test or mechanical-ratio objective remains.

Full utility/cost recheck return, typography normalized only:

Focused recheck: suitable to pilot; the user’s utility-and-cost preference is correctly incorporated. I1 is resolved.

Defects: None identified.

Nonblocking improvements: I2 — Align the evaluation wording with the setup exception. docs/proof-workflow.md:165 asks whether the test preceded “substantial work,”whilelines137–139 explicitly allow substantial justified test setup. Change the evaluation question to whether the test preceded downstream work relying on its result. This avoids penalizing an expensive but justified experiment for its necessary setup. Current-task wording repair;high confidence,negligiblecost.

Open questions or missing evidence: Q1 remains: prospective usefulness and reporting burden are unmeasured. The next authorized three-cycle window,includingunsuccessful/interruptedcycles,suppliestheevidence. This does not block accepting the configuration or authorize research now.

The revised protocol weighs expected learning/proof impact,decision-changinglikelihood,uncertainty,andpreparation/execution/validation/review/integration costs together. It permits costlier justified tests,rejectscheapnessandmechanicalratiooptimizationasobjectives,permitsnecessarysetup,andcomparespredictedwithobservedoutcomeswithoutinventingmeasurements. StableAGENTS.md andmeta-planguidancepreservesthepreferenceoutsidetheprovisionaltrial. Budget,trust,persistence,andmathematicalacceptanceremainunchanged.

I read both complete seven-file patches and verified their supplied hashes:
Working-tree taskpatch:87fde7df4f9cd4597576d3b69247d0560a9e3c7b400d6f8976f834e75640fbbe.
HEADselective-scopecandidate:ac7616c5b6a4411b3ca08d8d85b98fbf79289060b7dbf489ce658fa4ec7f2dab.
Read-only text comparison found identical nonblank additions/deletions in every file;differencesarecontext/locationandblank-lineplacement. This supports task-transform equivalence,withoutcertifyinglaterstagingorcommits. The original strategy guide/procedure coverage remains applicable;the newmeta-planandretrospectiveeditsintroducenosubstantivemathematicalargument. Caller checks were not rerun. No files were changed,andnobuilds,probes,services,ordelegationwereused.

Caller disposition I2: hypothesis and evaluation now refer to downstream work
relying on the test result, allowing justified costly test preparation. All
other authority and trial terms remain unchanged. Final recheck obtained.

Full final return, typography normalized only:

Final verdict: suitable to pilot; no acceptance-blocking findings.

Defects:none.
Improvements:I1andI2resolved. Hypothesis,executionrule,andevaluationnowconsistentlypermitjustifiedtestsetupwhilegatingdownstreamworkrelyingontheresult. No new improvement items.
Openquestions:Q1remainsnonblockingforconfiguration:usefulnessandreportingburdenrequireprospectiveevidencefromthenextauthorizedobservationwindow. No research authorization follows.

Verified final hashes91156e78169c7e7c1429522513a3ef0a9006b81091e4d1598339cdf163d742ee and1370c141c9431f5aa04a3eac92f129207a5ce47f93c3422cd8910019bc6bb2f9. Compared the final revision with the previously reviewed patch:onlythestatedtwowordingrepairschanged. Final working-tree andHEAD-scopepatcheshaveidenticalnonblankper-fileadditions/deletions.

Prior full strategy-guide/procedure coverage and verification limits remain unchanged. No edits,builds,probes,services,ordelegationwereperformed;laterstaging,checks,andpublicationremainthecaller’sresponsibility.

Whole cycle: no defects; two improvements implemented/rechecked; one open
prospective usefulness question retained. Post-change necessity check retained
one operational protocol, stable preference and entry-point pointers, with
observations in the existing log; no new metrics system or benchmark worker.
Acceptance is configuration only. Required final staged-scope/checks and normal
push verification follow; process benefits remain unmeasured.


## M4-P1 Cycle 1 review — 2026-12-22

Independent read-only subagent review (`M4-P1 Cycle 1 Adversarial Reviewer`,
separate context) read `AGENTS.md`, both full adversarial guides
(`docs/code-reviews/lean-proof-strategy-and-tooling-review.md`,
`docs/code-reviews/lean-adversarial-review-prompt.md`), the M4-P1 protocol
(`docs/proof-workflow.md`), the new section of `docs/m4-shared-residuals.md`,
the Cycle 1 receipt in `docs/research-log.md`, and the checker source. Scope:
paper proofs and M4-P1 compliance against baseline `515e6d4`; no Lean changes.

Initial verdict: core mathematical conclusions and Cycle 1 suspension decision
are sound, with 4 localized defects (D1–D4), 4 nonblocking improvements (I1–I4),
and 3 open questions (Q1–Q3):

- **D1 (repaired):** Added explicit $\psi\ge 0$ requirement and corrected lower
  bound from $\frac{2}{3}-O(1/L_n)$ to $\frac{2}{3}-o(1)$ for general
  nonnegative continuous $\psi$ (with $\frac{2}{3}-1/L_n$ when $\psi\equiv 1$
  on a neighborhood of $0$).
- **D2 (repaired):** Replaced false "generic coprime moduli" phrasing with
  failure of *uniform* vanishing over arbitrary coprime moduli $R\asymp 16^{2m/3}$
  via base-16-sparse $R=16^s-1$, and specified the first-period cutoff
  $\sum_{1\le k<16^m/R}|\widehat{\mu_m}(k R)|$ (equivalently $\sum_{k\ge 1}$ for
  the continuous level-$m$ Cantor probability measure).
- **D3 (repaired):** Split the $v_3(s_n)>n$ scope note into $v_3(s_n)=n+1$
  (equidistribution with $v_2(s'_n)=o(L_n)$ and odd prime-to-3 part in range)
  versus $v_3(s_n)\ge n+2$ (explicitly outside the proved exclusion, noting
  both uniform covering and consecutive-scale exclusion fail there).
- **D4 (repaired):** Changed the displayed rational-shadow setup to
  $c_n/(q_n E_n)-r_n/s_n=m_n+\varepsilon_n$ with $s_n\ge 1$ so the identity
  $d_n=s'_n q_n E_n\varepsilon_n$ holds literally for unreduced $a_n\in\mathbb{Z}$.
- **I1 (implemented):** Froze checker and stdout receipt in
  `/tmp/pi-m4-p1-cycle1-20261222/` with SHA-256 hashes (`checker.py`
  `d76b16c2bb742cdfc9fa58077aae2f1692bd426f4c3c2430ec4ec0fe74ffd96d`,
  `receipt.txt` `9649019c194a63cde17f67c8f42a64a56a0683a79252cc9283dc01ee23def2d9`).
- **I2 (implemented):** Tightened fixed $\eta>0$, integer $C\ge 0$, "along any
  subsequence of scales", and explicit primitive witness formula
  $a_n=(c_n-q_n k^*_{\nu_n})/E_n$.
- **I3 (declined/deferred as optional):** Extra checker assertions for
  absorption/next-digit-at-$k_4$ are not needed since the prose claims only the
  verified rational decompositions and exact shift counts.
- **I4 (implemented):** Added inapplicable-screen note and unmeasured timing
  note to the `docs/research-log.md` Cycle 1 receipt.
- **Q1 (retained & acted on):** Incorporated into Cycle 2 planning—prioritize
  non-coherence structure of $K_\infty$ or an orthogonal route over re-entering
  subexponential signed placement without a new mechanism past the $16^{-L}$
  measure and $i\ge L/7$ barriers.
- **Q2 (open):** Whether actual $K_\infty$ is rational, algebraic, or obeys a
  stronger 17-adic Diophantine constraint from the BBP row formula remains open.
- **Q3 (acknowledged):** Independent reviewer did not execute Python; caller
  froze checker and receipt hashes in `/tmp/pi-m4-p1-cycle1-20261222/`.

Focused follow-up recheck verdict: **clean pass, 0 remaining defects.** All four
defects (D1–D4) and implemented improvements (I1, I2, I4) verified resolved with
no new defects; Q1–Q3 properly retained; reviewer inspected
`/tmp/pi-m4-p1-cycle1-20261222/receipt.txt` verbatim (without executing Python).


## M4-P1 Cycle 2 review — 2026-12-22

Independent read-only subagent review (`M4-P1 Cycle 2 Adversarial Reviewer`,
fresh context) read both full adversarial guides
(`docs/code-reviews/lean-proof-strategy-and-tooling-review.md`,
`docs/code-reviews/lean-adversarial-review-prompt.md`), the M4-P1 protocol
(`docs/proof-workflow.md`), the new section of `docs/m4-shared-residuals.md`,
the Cycle 2 receipt in `docs/research-log.md`, and `/tmp/pi-m4-p1-cycle2-20261222/`
(`checker.py`, `receipt.txt`, and SHA-256 verification via `shasum -a 256`).
Scope: paper proofs and M4-P1 compliance against baseline `4423888`; no Lean changes.

Verdict: **clean pass — 0 defects found**, 6 minor nonblocking improvements
(I1–I6), and 3 open questions (Q1–Q3):

- **Defects:** None.
- **I1 (implemented):** Added explicit integrality justification
  $f_s(x)-f_s(y)\in\mathbb{Z}_{17}$ for all $s\ge 1$ supporting
  $v_{17}(A_1(m+1)-A_1(m))\ge 2m$, and updated radius phrasing to
  `radius >= 17^{-1/16} > 1/17`.
- **I2 (implemented):** Changed 2D LLL wording from "shortest vector" to
  "reduced vector" with the explicit factor-2 conversion
  $\|b_1\|_\infty\le\|b_1\|_2\le\sqrt{2}\,\lambda_1\le 2\max(|p|,|q|)$, giving
  $\max(|p|,|q|)\ge 1.57\times 10^{24}>10^{24}$.
- **I3 (implemented):** Tightened the irrationality-measure exponent to
  $B_n\ge E_n^{1/(\mu+o(1))}$, cross-referenced $B_n$, and noted Minkowski's
  universal lower bound $\mu_{17}(K_\infty)\ge 2$ for every irrational
  $K_\infty\in\mathbb{Z}_{17}$.
- **I4 (implemented):** Clarified "subtracting (eliding) the single fixed
  canonical lift $k_n/E_n$ restores the $1/E_n$ factor."
- **I5 (implemented):** Added the explicit `inconclusive` branch to the Cycle 2
  `docs/research-log.md` receipt and replaced informal "Theorem 1B"/"Theorem 2"
  labels with explicit links to Cycle 1's subsections.
- **I6 (deferred/no-op):** Frozen `checker.py` docstring discrepancies (`M=4`,
  `a=1..16`) do not affect `docs/m4-shared-residuals.md` or `receipt.txt`, which
  accurately report what actually ran.
- **Q1 (acknowledged):** Reviewer independently verified SHA-256 hashes,
  hand-checked $\nu=1$, the $O(M^3)$ invariant, and Minkowski bounds, without
  executing `checker.py`.
- **Q2 (open):** Irrationality/transcendence of $K_\infty$ remains open (not
  needed to suspend the first-pole route given Obligation 2's fixed-lift rarity).
- **Q3 (action for Cycle 3):** Exact non-shadow Cycle 3 pre-test (missing
  implication and positive/negative/inconclusive branches) will be recorded
  before starting Cycle 3.


## M4-P1 Cycle 3 review — 2026-12-22

Independent read-only subagent review (`M4-P1 Cycle 2 Adversarial Reviewer`,
reading both full adversarial guides
`docs/code-reviews/lean-proof-strategy-and-tooling-review.md` and
`docs/code-reviews/lean-adversarial-review-prompt.md`, plus
`docs/proof-workflow.md`, `docs/m4-non-shadow-obstructions.md`,
`docs/research-log.md`, `docs/m4-handoff.md`, `docs/proof-plan.md`,
`PiDisjunctivity/BBP/Orbit.lean`, `docs/m4-prime-compression.md`, and
`/tmp/pi-m4-p1-cycle3-20261222/{checker.py,receipt.txt}`) audited Cycle 3 and
the M4-P1 three-cycle process evaluation against baseline `41fac8b` (no Lean
changes).

Initial verdict: core conclusions substantially sound, with **5 localized
defects (D1–D5)**, 6 nonblocking improvements (I1–I6), and 2 open questions
(Q1–Q2). All 5 defects and applicable improvements were repaired before
focused follow-up recheck:

- **D1 (repaired):** Replaced the invalid 2D torus shift $Z_0 = i(\xi - \pi)/4$
  in `docs/m4-non-shadow-obstructions.md` §3.3 (echoed in `research-log.md` and
  `m4-handoff.md`) with a valid 2D Gaussian-base avoiding seed shift
  $Z_0 = (\zeta_{\mathrm{G}} - S)/(1+2i) \pmod{\mathbb{Z}[i]}$ (explicitly
  noting $r_n = -2/n$ for odd $n$ and $0$ for even $n$, and explaining why a
  purely imaginary shift rotates and mixes real/imaginary parts).
- **D2 (repaired):** Fixed the inverted inequality direction in §2.2 by citing
  the reviewed actual reduced odd denominator asymptotic
  $\log D_{n+1} = 6n + o(n)$ ([m4-prime-compression.md](../m4-prime-compression.md),
  plus the elementary single-pole lower bound $\ge (\frac{10}{3}-o(1))n$) and
  the reviewed exact $2$-adic reflected-zero isometry
  $v_2(16^n S_n) = v_2(n+1)$ ([m4-two-adic-reflection.md](../m4-two-adic-reflection.md)),
  giving $\log Q_n = (\log 16 + 6)n + o(n)$ and $-\log|\pi - S_n|/\log Q_n = \frac{\log 16}{\log 16 + 6} + o(1) \approx 0.31605 \ll 1$.
- **D3 (repaired):** Corrected Theorem 4.2(4) so Bellard's base-$-1024$ and
  other power-of-$2$ BBP formulas use matched seeds $\alpha_j = \{(\xi - \pi)/b_j\}$
  (tracking $\{b_j^n \xi - R_j(n)\}$ inside the proper closed nowhere-dense set
  $\bigcup_{s=0}^3 (\pm 2^s K_w) \bmod 1$ up to $R_j(n)\to 0$) and yield a
  null-BBP step-by-step difference only after re-indexing to a common base $2^R$.
- **D4 (repaired):** Removed the internal contradiction in §5 and
  `m4-handoff.md` by separating "$\pi$ is not Sturmian" (which *would* follow
  from a purely Front 1 Diophantine bound $\mu(\pi) < 2.50994$ via
  Bugeaud–Kim 2019) from $\mu=2$-surviving milestones ("$\pi$ is not
  $16$-automatic" via $\xi_{\mathrm{TM}}$ and "$\ge 3$ hex digits i.o." via
  KLW 2004 on a 2-digit OSC Cantor set), and phrasing the unbricked frontier as
  a disjunction: *either* rational-seed + joint multi-prime BBP interaction,
  *or* a non-BBP global period/functional identity.
- **D5 (repaired):** Corrected bibliographic citations to Wu (*Ann. of Math.*
  189 (2019), 707–751) and Host (*Israel J. Math.* 91 (1995), 419–428).
- **I1 (implemented):** Clarified $\times 16$-invariance of $F$ on
  $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ (identifying $0 \sim 1$).
- **I2 (implemented):** Added Veronese pushforward citation for KLW (2004)
  $w_d(x)=d$, full Waldschmidt (1978) citation, Mosquera–Shmerkin (2018), and
  Baker–Banaji (*Math. Ann.* 392 (2025), 209–261).
- **I3 (implemented):** Narrowed real base-5 tail blowup range to
  $n < k < 2n - O(\log n)$ (exponential contraction beginning for $k > 2n$).
- **I4 (implemented):** Clarified "closed, nowhere-dense measure-0 translates"
  in the $y_0 \in \mathbb{Q}$ justification.
- **I5 (deferred/no-op):** Frozen `checker.py` docstring wording (`n=0..60`,
  `D_n vs L_n`) does not affect `receipt.txt` or the owning document.
- **I6 (implemented):** Added explicit `proof-workflow.md` line 188 disclaimer
  ("no automatic extension of the trial, new spend, or research authorization is
  granted") to the M4-P1 evaluation, trimmed `m4-handoff.md` to a concise
  restart pointer, and scheduled focused follow-up recheck before committing.
- **Q1 (addressed in recheck):** Initial reviewer's `shasum -a 256` / `git log`
  command timed out on permission prompt; verified in focused recheck below.
- **Q2 (implemented):** Cited Chow–Varjú–Yu strictly as `arXiv:2402.18395`.
- **Focused recheck (complete — conditional pass resolved):** Independent
  read-only subagent (`M4-P1 Cycle 3 Focused Recheck Reviewer`, fresh context)
  verified all five original repairs (D1–D5), improvements I1–I6, Q2, and the
  M4-P1 three-cycle process evaluation, independently executed `shasum -a 256`
  (exact match on both `/tmp/pi-m4-p1-cycle3-20261222/{checker.py,receipt.txt}`
  digests) and `git log`/`git diff` (resolving Q1), and audited all 14 external
  bibliographic citations. Recheck flagged 3 one-line fixes and 1 optional
  wording improvement, all immediately applied before commit:
  - **Recheck D1 (fixed):** Narrowed the parenthetical single-pole lower bound
    in §2.2 to $p \in ((8n+5)/3, 8n+5]$ ($p \equiv 1,5 \pmod 8$) and
    $p \in ((8n+5)/3, 4n+3]$ ($p \equiv 3,7 \pmod 8$), giving
    $\ge (\frac{10}{3} - o(1))n$ (excluding two-pole primes $p \in (2n, 8n/3]$
    such as $n=8, p=19$ and $n=9, p=23$).
  - **Recheck D2 (fixed):** Corrected Mosquera–Shmerkin (2018) citation to
    *Ann. Acad. Sci. Fenn. Math.* 43 (2018), 823–834.
  - **Recheck D3 (fixed):** Corrected Barak Weiss (2001) citation to
    *Proc. R. Soc. Lond. Ser. A* 457 (2001), 949–952.
  - **Recheck I1 (implemented):** Replaced "canonical Gaussian base-$(1+2i)$
    digit system" with "symmetric Gaussian base-$(1+2i)$ digit set
    $\{0, \pm 1, \pm i\}$" to avoid Kátai–Szabó CNS terminology ambiguity.
  - **Open questions:** None remaining; ready for validation and commit.


## M4-P1 Cycle 4 review — 2026-12-23

Independent read-only adversarial subagent (`M4-P1 Cycle 4 Adversarial Reviewer`,
fresh context reading both full adversarial guides, `docs/gemini-review.md`,
`docs/m4-non-shadow-obstructions.md` §6, `docs/research-log.md`,
`docs/m4-handoff.md`, `docs/m4-prime-compression.md`, and
`/tmp/pi-m4-p1-cycle4-20261222/{checker.py,receipt.txt}`, plus independently
verifying SHA-256 digests and `git status`/`git diff` against `fa204d2`) audited
Cycle 4 (doc-only, zero Lean changes).

Verdict: **conditional pass — core Cycle 4 mathematics and negative conclusions
are sound, with 4 localized defects (D1–D4), 3 nonblocking improvements
(I1–I3), and 3 open questions (Q1–Q3).** All 4 defects and applicable
improvements were repaired before focused recheck:

- **D1 (repaired):** Qualified §6.2 heading, Proposition 6.2 title,
  `research-log.md`, and `m4-handoff.md` to **expected-count (measure)
  rational-proximity no-go theorem** (explicitly distinguishing expected/shift-averaged
  count from an all-$q$ arithmetic lower bound).
- **D2 (repaired):** Replaced unqualified `\tau = 2` for continued-fraction
  convergents of $\pi$ with `\tau_n > 2` and `\limsup \tau_n = \mu(\pi) \le 7.103205`
  (conjectured value $2$).
- **D3 (repaired):** Replaced false `=` with `\ge \lfloor D_{n+1}/16^n\rfloor =`
  in Proposition 6.1(1) for general $L \le n$.
- **D4 (repaired):** Disambiguated $K_{16,\mathcal{D}}$ (allowed digit set) vs.
  $K_{16}^{\neq d_w}$ / $K_{16}^{\neq F}$ (omitted digit) across §6.1–6.3.
- **I1 (implemented):** Updated $\rho_{\mathrm{BBP}} = \lambda/\log|b|$ for
  alternating/negative bases, clarified $D_{n+1}$ vs. $D_n$, $\tilde{u}_n$, and
  $n \ge N_0 \ge 2$ zero wrap-around, tightened Prop 6.1(3) to $y_n^{\mathrm{fake}} \in [1/15, 2/15)$
  and $|c_n| < 16/L_{n-1}$ (noting the countermodel drops slow positive forcing
  $c_k = 1/k$ as well as polynomial denominators), fixed rounding directions
  ($> 750.13$, $\ge q_n^{0.83465}$), clarified $426880\sqrt{10005}/\pi$ and
  probability-normalized discrete $\ell^1$ sum $= 2$, fixed dummy variable $\zeta$
  in §6.3, and updated `m4-handoff.md` heading date to `2026-12-23`.
- **I2 (deferred/no-op):** Frozen `checker.py` already has tail error $< 10^{-31}$
  at $N_{\mathrm{prec}}=80$; explicit carry-margin enclosure will be added on
  future checkers.
- **I3 (implemented):** Added explicit transfer/stopping gate for Priority 1C
  and calibrated Priority 2 scope in §6.3.
- **Q1–Q3 (retained):** All-$q$ arithmetic lower bound (Q1, decoupled by D1),
  Bellard exact reduced-denominator lower bound (Q2, explicitly caveated), and
  possible extra $\gcd(a_n, b_n)$ in Zeilberger–Zudilin linear forms (Q3, never
  exceeding $\mu(\pi) \le 7.103205$).
- **Focused recheck (complete — PASS, 0 defects):** `M4-P1 Cycle 4 Adversarial
  Reviewer` verified all four repairs (D1–D4) and improvements (I1, I3),
  hand-checked $\theta_{16} = 0.108\dots_{16}$ ($N_0 \ge 2$),
  $|c_n| < 16/L_{n-1}$, $y_n^{\mathrm{fake}} \in [1/15, 2/15)$ for $n \ge 5$,
  and confirmed `git diff --stat fa204d2` (4 doc files, zero Lean changes) with
  0 remaining defects; ready for validation and commit.


## M4-P1 Cycle 5 review — 2026-12-23

Independent read-only adversarial subagent (`M4-P1 Cycle 5 Adversarial Reviewer`,
fresh context reading both full adversarial guides, `docs/gemini-review.md`,
`docs/m4-multiprime-bbp-dynamics.md`, `docs/research-log.md`,
`docs/m4-handoff.md`, `docs/m4-prime-compression.md`, and
`/tmp/pi-m4-p1-cycle5-20261223/{checker.py,receipt.txt}`, plus independently
verifying SHA-256 digests and `git status`/`git diff` against `47e1546`) audited
Cycle 5 (doc-only, zero Lean changes).

Verdict: **partial mathematical pass — Prop. 1.1, Track 1A/1B obstructions,
Theorem A statement, Theorem B(1), and pairwise-multiplicatively-independent
Theorem B(2) stand unconditionally, with 4 localized defects (D1–D4), 3
nonblocking improvements (I1–I3), and 2 open questions (Q1–Q2).** All 4 defects
and improvements were repaired before focused recheck:

- **D1 (repaired — High):** The Multiplicative-Equivalence-Class Non-Cancellation
  proof for arbitrary dependent $c_r$ in Theorem B(2) was refuted by explicit
  counterexamples ($\alpha_{2,15} + 14\alpha_{2,225}$ collapsing $v_5(M_j)=0$
  identically on $[15^{2k}, 15^{2k+1})$, and $(4, 16, 8)$ with $b=3, p=2$).
  Restricted Theorem B(2) (across `m4-multiprime-bbp-dynamics.md`,
  `research-log.md`, and `m4-handoff.md`) to **pairwise multiplicatively
  independent** integers $c_1, \dots, c_s \ge 2$ coprime to $b$ (fixing the
  slope biconditional to $p \mid c_r, p \mid c_{r'}$, where strict slope
  dominance gives $t=1$ and zero cancellation), while preserving the general
  dependent composite-$g$ question explicitly as open (Q1).
- **D2 (repaired — Medium):** Replaced the broken $R < M^\delta$ trivial bound
  in Theorem A Step 4 (which failed for $\delta \in (5/6, 1]$) with the direct
  $d=2$ bound on any remainder block $1 \le R < M$:
  $\ll_{b,S,\sigma} R^{1+\varepsilon}(M^{-1/3} + M^{1/3}/R + M/R^2)^{1/2} \le 3 M^{5/6+\varepsilon} < 3 L M^{-1/6+\varepsilon} \le 3 L M^{-\sigma}$
  (with $\varepsilon = \frac{1}{2}(\frac{1}{6}-\sigma) > 0$, noting $\sigma < \sigma_{\max}(\delta) \le 1/6$ and shifted coprime numerators $a b^{jM}$).
- **D3 (repaired — Medium-Low):** Added $\sigma$-dependence to Theorem A's
  implied constant ($\ll_{b,S,\delta,\sigma}$).
- **D4 (repaired — Low):** Replaced the false literal inequality
  $t_0 P \cdot Z^{1+\varepsilon} \le L^{1+\varepsilon}$ with
  $\frac{L}{2 t_0 P} \le Z_w \le \frac{3 L}{2 t_0 P} \implies t_0 P \cdot Z_w^{1+\varepsilon} \le (\frac{3}{2})^{1+\varepsilon} L^{1+\varepsilon}$.
- **I1 (implemented):** Set $\delta = \frac{9\theta}{10s}$ in Theorem B so
  $\theta = 3/4, s = 2$ gives $\delta = 27/80 > 1/3$ and genuinely uses cubic
  Weyl differencing $d = 3$.
- **I2 (implemented):** Clarified §1.2.2 as the expected real-part ($\cos$)
  full-$\mathrm{QR}_p$ bias inherited by $-\mathrm{QR}_p^{(4)}$ by evenness of
  $\cos$, and distinguished non-frozen $N=1500$ scratch diagnostics from the
  frozen packet.
- **I3 (implemented):** Added $A(k) \in \mathbb{Z}_{(2)}$ note, even $n \ge 2$
  eligibility for $p = 4n+5$, $P \le M^{1/(d+1)}$ directly, $Q_d(w)$ notation,
  $n_0^s \le N^s$, $y \to \infty$ for $\Theta_2(y) \to \frac{1}{2}\log 3$, and
  mod-1 congruence phrasing in `m4-handoff.md`. (Frozen `checker.py` docstring
  `m=1..80` left unchanged to preserve verified SHA-256.)
- **Q1–Q2 (retained):** General multiplicatively dependent composite-$g$ case
  of Theorem B(2) remains open (Q1); larger scratch runs ($N=1500$, $m\le 150$,
  $N=100{,}000$) remain clearly distinguished from the frozen packet (Q2).
- **Focused recheck (complete — PASS, 0 defects):** `M4-P1 Cycle 5 Adversarial
  Reviewer` verified all four repairs (D1–D4) and all three improvements
  (I1–I3) across `docs/m4-multiprime-bbp-dynamics.md` (310 lines),
  `docs/research-log.md`, `docs/m4-handoff.md`, and `m4-continuation-review.md`,
  hand-checking the strict slope-dominance proof, the direct $d=2$ remainder
  bound, $\delta = \frac{9\theta}{10s}$, and `git diff --stat 47e1546` (4 doc
  files, zero Lean changes) with 0 defects remaining; ready to commit.


## M4-P1 Cycle 6 review — 2026-12-23

Independent read-only adversarial subagent (`M4-P1 Cycle 6 Adversarial Reviewer`,
fresh context reading both full adversarial guides, `docs/gemini-review.md`,
`docs/m4-mahler-separation.md`, `docs/research-log.md`, `docs/m4-handoff.md`,
`docs/m4-generating-functions.md`, `docs/m4-two-adic-models.md`,
`docs/m4-two-adic-reflection.md`, and
`/tmp/pi-m4-p1-cycle6-20261223/{checker.py,receipt.txt}` plus
`verify_track2a.py`, independently verifying `git diff` against `9a295f9` and
bibliographic references via web search) audited Cycle 6 (doc-only, zero Lean
changes).

Verdict: **conditional pass — core mathematics (Prop. 1.1 $H(16)$ closed form,
prime splitting, $H_\infty(1/16) = -16 B(-1) = 0$, §1.2–§2 countermodels and
radial decoupling, §3 carry-digit identity, Hankel, and $\mathbb{F}_p$-rank
exclusion) and the strategic closure of Priority 2 are sound, with 3 bounded
defects (D1–D3), 4 nonblocking improvements (I1–I4), and 4 open questions
(Q1–Q4).** All 3 defects and all 4 improvements were repaired before focused
recheck:

- **D1 (repaired — Medium-High):** $|\mathrm{ker}_2(b)| \ge 254$ implies
  $\ge 254$ states only for an **LSB-first** $2$-DFAO on $\pi$'s $0$-indexed
  fractional binary bits, and only $\ge \lceil\log_2 254\rceil = 8$ states for
  an **MSB-first** $2$-DFAO (refuted by an explicit 11-state MSB-first
  counterexample with $|\mathrm{ker}_2| \ge 256$). Rephrased across
  `m4-mahler-separation.md`, `research-log.md`, `m4-handoff.md`, and
  `checker.py`.
- **D2 (repaired — Medium):** Replaced the miscited complex monograph
  Waldschmidt (2000) and uninspected Russian Kaufman (1971) citation with the
  **$p$-adic Analytic Subgroup Theorem** (Fuchs–Pham, *p-Adic Numbers
  Ultrametric Anal. Appl.* 7 (2015), 143–156, `arXiv:1502.00768`; *Glas. Mat.*
  51 (2016), `arXiv:1412.1248`) on $\mathbb{G}_a \times \mathbb{G}_m^5$, with
  explicit $N = 4$ power-scaling placing all five $\alpha_j^4$ inside
  $v_2(\alpha_j^4 - 1) > 1$ ($\min_j = 5/2$).
- **D3 (repaired — Medium):** Made `/tmp/pi-m4-p1-cycle6-20261223/`
  self-contained by moving `verify_track2a.py` inside the frozen directory
  (referenced via `Path(__file__).with_name("verify_track2a.py")`), echoing
  full Track 2A witness output into `receipt.txt`, adding explicit `assert`s in
  `verify_track2a.py` on LLL degrees 1–5 non-survival, empirical $c_1$,
  `K_osc` strict interval containment, and `log_lcm_per_n` / $\sigma(H)$,
  rerunning (`exit 0`), and updating all three SHA-256 digests (`checker.py`
  `e31765de...`, `verify_track2a.py` `c2cd130a...`, `receipt.txt` `2d4521b3...`).
- **I1–I4 (all implemented):** Specified the inhomogeneous BBP ODE
  $L_{\mathrm{BBP}} f(z) = R(z)$ for uniqueness of $H_\infty(z)$ (I1); labeled
  `K_osc`'s `y_vals` as the leading term $\frac{1}{15}(1-z)K_{\mathrm{osc}}(z)$
  and noted $Y^*(z)$ is a $2$-adic formal series rather than real-bounded (I2);
  added explicit Machin guard-margin `assert` and aligned the `[2B-1]` comment
  in `checker.py` (I3); cited Adamczewski–Dreyfus–Hardouin (*J. Amer. Math.
  Soc.* 34 (2021), 475–503) for full differential hypertranscendence of
  non-rational Mahler power series (I4).
- **Q1–Q4 (dispositions):** Q1 (external scratch `verify_track2a.py` hash)
  resolved by D3; Q2 (Kaufman 1971 Russian text) resolved by D2's switch to
  Fuchs–Pham (2015/2016); Q3 (review link target) resolved by this section;
  Q4 (`V`, `PiHexadecimalDisjunctivity`, non-$16$-automaticity open) retained.
- **Focused recheck (complete — PASS, 0 defects):** `M4-P1 Cycle 6 Adversarial
  Reviewer` independently verified all three repairs (D1–D3), all four
  improvements (I1–I4), Q1–Q3 resolution, all three SHA-256 digests in the
  self-contained `/tmp/pi-m4-p1-cycle6-20261223/` packet, the five $N=4$
  $2$-adic valuations ($v_2(\alpha_j^4 - 1) \ge 5/2 > 1$), the Fuchs–Pham
  $\mathbb{G}_a \times \mathbb{G}_m^5$ splitting argument, Machin guard
  enclosure, and `git diff --stat 9a295f9` (4 doc files, zero Lean changes)
  with 0 defects remaining; ready for validation and commit.


## M4-P1 Cycle 7 review — 2026-12-23

Independent read-only adversarial subagent (`M4-P1 Cycle 7 Adversarial Reviewer`,
fresh context reading both full adversarial guides,
`docs/m4-rational-orbit-rigidity.md`, `docs/research-log.md`,
`docs/m4-handoff.md`, `/tmp/pi-m4-p1-cycle7-20261223/{checker.py,receipt.txt}`,
independently verifying SHA-256 hashes, `git diff --stat 13742de`, live
bibliographic records, and running read-only algebraic verification checks)
audited Cycle 7 (doc-only, zero Lean changes).

Verdict: **Main Theorem 1.1 is mathematically sound and genuinely closes
Priority 3, with 5 localized defects (D1–D5), 3 nonblocking improvements
(I1–I3), and 2 open questions (Q1–Q2).** All 5 defects and all 3 improvements
were repaired before focused recheck:

- **D1 (repaired):** Fixed Model 5 contrast benchmark in §1.4 & Table 1.5:
  corrected the reversed inequality ($q_k = 16^{2^k}-1 < n_k^4 \implies s_{n_k} = 1/q_k \sim n_k^{-4}$),
  corrected the false "exponentially growing orbit denominator / `exp. LCM`"
  to $O(n^6)$ (since $2^k \mid 2^K$ collapses $\operatorname{lcm}_{k \le K}(16^{2^k}-1) = 16^{2^K}-1 < n_K^4$,
  now explicitly asserted in `checker.py`), and added the 2-line disjoint
  $2$-adic partition proof of $y_{n+1} \in [\frac{112}{585}, \frac{4}{15})$.
- **D2 (repaired):** Fixed Variant B's exact negative modulo-$1$ remainder
  index condition in §1.3 item 2 from $0 \le u \le v(n)-1$ to
  $0 \le u < v(n-u),\, n-u \ge m_0$ (eliminating the spurious $u = v(n)-1$
  term at jumps $n = 16^k$, explicitly verified at $n = 4096 = 16^3$ in
  `checker.py`).
- **D3 (repaired):** Corrected the erroneous Haydn–Nicol–Török–Vaienti
  citation in §2 and `research-log.md` to ***Trans. AMS* 369(8) (2017),
  5293–5316**.
- **D4 (repaired):** Replaced the false monotonicity claim for $r_K(m)/m$ in
  Theorem 1.1 Condition 3 with the smooth strictly decreasing upper envelope
  $U_K(m) := \frac{\frac{K+2}{4}\log_2 m + R_K + 1}{m}$ on $[3, \infty)$.
- **D5 (repaired):** Removed the `if start < m0:` divergence from `b_buffered`
  in `checker.py` so Models 3A/3B match the doc identically; added exact
  single-denominator divisibility assertions for Models 3A/3B (`n >= m0`),
  exact two-consecutive-factor divisibility assertions for Model 4, and the two
  missing Variant B proof steps (`(n/m)^3 < 1.11` and $m_{\max} < 2 m_{\min}$)
  in §1.3; reran `checker.py` (`exit 0`) and updated SHA-256 digests
  (`checker.py` `416c6cea...`, `receipt.txt` `f69f49ec...`).
- **I1–I3 (all implemented):** Added $n = 0$ odd-denominator sentence,
  Condition 2 monotonicity citation, and cubic-base $K=1$ integral in §1.2–1.3
  (I1); fixed Bugeaud (2011) unnumbered Theorem and Lagarias (2001) Theorem 3.3
  description (I2); added explicit Wave-2 stop/pivot rule to Priority 3
  standalone Lean 4 formalizations after Cycles 8–9 in §3.2 (I3).
- **Q1–Q2 (dispositions):** Q1 (Walls A & B) active in Cycle 8; Q2 (updated
  packet rerun & hashes) resolved by D5.
- **Focused recheck (complete — PASS, 0 defects):** `M4-P1 Cycle 7 Adversarial
  Reviewer` verified all five repairs (D1–D5), all three improvements (I1–I3),
  Q2 resolution, both SHA-256 digests in `/tmp/pi-m4-p1-cycle7-20261223/`
  (`checker.py` `416c6cea...`, `receipt.txt` `f69f49ec...`), Model 5's
  $O(n^6)$ LCM collapse, Variant B's exact $n = 4096$ remainder check, smooth
  envelope $U_K(m)$, Variant A doc/checker alignment, and `git diff --stat 13742de`
  (4 doc files, zero Lean changes) with 0 defects remaining; ready for
  validation and commit.


## M4-P1 Cycle 8 review — 2026-12-23

Independent read-only adversarial subagent (`M4-P1 Cycle 8 Adversarial Reviewer`,
fresh context reading both full adversarial guides,
`docs/m4-global-rigidity-collapse.md`, `docs/research-log.md`,
`docs/m4-handoff.md`, `docs/m4-two-adic-models.md`,
`docs/m4-rational-orbit-rigidity.md`, and all four files in
`/tmp/pi-m4-p1-cycle8-20261223/`, independently verifying all 4 SHA-256 hashes,
`git diff --stat c7c40f8`, and live bibliographic records) audited Cycle 8
(doc-only, zero Lean changes).

Verdict: **substantively sound — every principal theorem of Track 8A (Theorems
1.1–1.4, Cor. 1.2) and Track 8B (Theorems 2.1–2.4) holds as advertised and
legitimately closes Walls A & B onto Wall C, with 4 localized doc-only defects
(D1–D4), 4 nonblocking improvements (I1–I4), and 2 open side questions
(Q1–Q2).** All 4 defects and I1–I3 were repaired cleanly without altering the
frozen verification packet:

- **D1 (repaired):** Corrected Cilleruelo (2011) citation from *Adv. Math.* 226
  to ***Compos. Math.* 147(4) (2011), 1129–1150**.
- **D2 (repaired):** Updated Theorem 2.4 Subcase-1a exit bound from `<= 106` to
  `<= 111 steps` matching the stated `> 1.01` growth factor ($1.01^{111} > 3$).
- **D3 (repaired):** Separated the $k = 1$ step ($\zeta_1 = p_1 \le 0.73$,
  $T_1'(u) < \frac{1}{63}$) from $k \ge 2$ ($\zeta_k \le 0.5329$,
  $T_k'(u) < \frac{1}{86}$) in Theorem 2.4, yielding
  $|\ln(M_m'(v)/M_m'(w))| \le \frac{2}{47}(1 + \frac{1}{63}\cdot\frac{86}{85}) < 0.0433 < 0.044$.
- **D4 (repaired):** Clarified Theorem 1.2(B)'s comparison remark to note
  $D \ge r + 2$ matches Theorem 1.1's $O(n^{r+K+3})$ within $+1$ at $K = 0$
  (and up to $n^{o(1)}$ if $v_n$ is tightened to $r\lfloor\log_2(n+2)\rfloor + \omega(1)$).
- **I1–I3 (implemented); I4 (noted in doc):** Updated Theorem 2.4 to two-sided
  snapping clearance ($< 0.30$ in 1a, $< 1.60$ in 1b) and exact $11.25\%$ vs.
  $>12.9\%$ avoided-band measure (I1); added non-decreasing $\psi \uparrow \infty$
  in Cor. 1.2 (I2); added $r=0$ case in Theorem 1.2(B), explicit definition of
  $\mathcal{M}(C,D,c_0)$ in Theorem 2.1, and $Q \not\equiv 0$ + nonvanishing
  on $\mathbb{Z}_{\ge 1}$ precision in Theorem 2.2 and `research-log.md` (I3);
  noted Check 4's witness scaling $Q_m = \lfloor 300/W_{\mathrm{mom}}\rfloor + 1$
  in Theorem 2.4 while leaving the verified frozen packet untouched (I4).
- **Q1–Q2 (retained as nonblocking side questions):** Exact Wall-A rationality
  threshold $\rho_* \in [1.0201, 2]$ (Q1) and sharp Wall-B linear slope between
  $r = D - 2$ and $r = 12D + 3$ (Q2); neither affects the closure of Walls A & B.
- **Focused recheck (complete — PASS, 0 defects):** `M4-P1 Cycle 8 Adversarial
  Reviewer` verified all four doc-only repairs (D1–D4), all four improvements
  (I1–I4, plus the optional $s D - \alpha$ $s=0$ polish applied on line 153),
  all 4 unchanged SHA-256 digests in `/tmp/pi-m4-p1-cycle8-20261223/`, and
  `git diff --stat c7c40f8` (4 doc files, zero Lean changes) with 0 defects
  remaining; ready for validation and commit.


## M4-P1 Cycle 9 review — 2026-12-23

Independent read-only adversarial subagent (`M4-P1 Cycle 9 Adversarial Reviewer`,
fresh context reading both full adversarial guides,
`docs/m4-adelic-wall-c.md`, `docs/research-log.md`, `docs/m4-handoff.md`,
`/tmp/pi-m4-p1-cycle9-20261223/{checker.py,receipt.txt}`, independently
re-executing `checker.py` to match `receipt.txt`'s SHA-256 byte-for-byte,
inspecting `.lake/packages/mathlib` for all 12 cited Mathlib `v4.37.0-rc1`
declarations, and verifying `git diff --stat d07ccf8` and live 2025–2026
journal references) audited Cycle 9 (doc-only, zero Lean changes).

Verdict: **conditionally sound — Theorem 1.1 ($p=5$ non-cancellation on $A(n)$)
is airtight, Theorem 1.2 ($\log v_{n+1} = 8n + o(n)$ on $4 C(n), F(n)$ vs.
$6n + o(n)$ on $A(n), -A^-(n)$) is true, the Wave-2 pivot to standalone Lean 4
formalizations is well-justified, with 3 targeted doc-only defects (D1–D3),
3 nonblocking improvements (I1–I3), and 2 open questions (Q1–Q2).** All 3
defects, all 3 improvements, and Q2's deferral disposition were applied cleanly
without altering the frozen verification packet:

- **D1 (repaired — Moderate):** Split §1.4's Wall-C avoiding-model bullet so
  exact top-octave equality ($3{,}507/3{,}507$ pairs), $N=2000$ $45$-pair
  Rayleigh correlations, and $100\%$ anti-phase-locking ($|C(1,1)| = 1.0000$)
  are attributed specifically to $4 C(n)$, while $F(n)$ is stated accurately
  as the fixed rational rescaling $y_{n+1}^{(F, p)} = \{15\cdot 2^{-1}\cdot 16^n / p\}$
  ($p \in (4n+7, 8n+5], p > 7$) phase-locked onto the $3$-cycle
  $\{\frac{11}{21}, \frac{8}{21}, \frac{2}{21}\}$ ($|C(1,1)| \to \sqrt{2}/3$).
- **D2 (repaired — Moderate):** Replaced the ill-typed claim that irrational
  avoiding shifts $\alpha$ share the Sylow tower $(y_{n+1}^{(p)})_p$ (across
  `m4-adelic-wall-c.md` and `research-log.md`) with the exact statement that
  they share the forcing Sylow tower $(A^{(p)}(n))_p$ and zero-initialized
  rational Sylow partial-sum tower $(y_{n+1}^{(p)})_p$ up to the Archimedean
  seed twist $y_{n+1}^{(\alpha)} = \{16^{n+1}\alpha + \sum_p y_{n+1}^{(p)}\}$
  (noting $y_{n+1}^{(\alpha)} \notin \mathbb{Q}/\mathbb{Z}$ has no torsion
  Sylow decomposition).
- **D3 (repaired — Minor):** Added the complete 3-line proof of Theorem 1.2(3)
  (mirror forcing $-A^-(n)$: $\sum (-A^-)16^{-n} = \pi$,
  $C_{h,\sigma,\ell}^{(-A^-)} = -C_{h,-\sigma,\ell}^{(A)} \ne 0$, eligible
  primes $\theta(8n+7;4,3)+\theta(4n+1;4,1) = 6n+o(n)$, disjoint $3\bmod 4$
  top-octave support).
- **I1–I3 (all implemented):** Added the three 1-line upper-bound / avoidance
  justifications in Theorem 1.2(1)–(2) (I1); added Cycle 9 Theorem 1.1
  (`BBP/FiveAdicNonCancellation.lean`, ~95 LOC) as a fourth fast-win file in
  Phase A and harmonized Phase B's LOC estimate to `~1,150–1,380 LOC` across
  all three docs (I2); clarified rational altered seeds $\alpha = r/s$ as
  diagnostic invariance checks rather than avoiding countermodels (I3).
- **Q1–Q2 (dispositions):** Q1 (`Normality.lean` pilot validation for Phase B)
  incorporated explicitly into §2.2; Q2 (explicit deferral of Cycle 7 Thm 1.1
  and Cycle 8 Thm 1.1 behind Phase A+B) recorded in §2.2.
- **Focused recheck (complete — PASS, 0 defects):** `M4-P1 Cycle 9 Adversarial
  Reviewer` verified all three doc-only repairs (D1–D3), all three improvements
  (I1–I3), Q1–Q2 dispositions, both unchanged SHA-256 digests in
  `/tmp/pi-m4-p1-cycle9-20261223/`, and `git diff --stat d07ccf8` (4 doc files,
  zero Lean changes) with 0 defects remaining; ready for validation and commit.


## Wave-2 Priority 3 Phase A Lean 4 review — 2026-12-23

Independent read-only adversarial Lean proof subagent (`Wave-2 Phase A Lean 4
Adversarial Reviewer`, fresh context reading both full adversarial guides,
`AGENTS.md`, `docs/gemini-review.md`, `lakefile.toml`, `PiDisjunctivity.lean`,
`Test.lean`, `PiDisjunctivity/Conjectures.lean`, all 4 new Phase A Lean files
totaling 2,045 LOC, and the owning paper docs) audited Wave-2 Priority 3 Phase A
against baseline `b5bc8b4`.

Verdict: **PASS — 0 defects (D: none) on static mathematical and trust review.**
All four Phase A modules faithfully formalize their advertised theorems directly
against Mathlib `v4.37.0-rc1` and the exact repository BBP definitions
(`bbpCoeff`, `bbpRecurrence`, `bbpPartialSumRat`, `bbpCoeffRat`), with zero
`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, or `implemented_by`,
MIT SPDX / `Adam Feuer` headers, and `PiDisjunctivity/Conjectures.lean`
completely untouched (`V` remains honestly open at `0%`).

- **D: none.**
- **I1 (implemented):** Added concrete non-vacuity and sharp-boundary `example`s
  in `Test.lean` (`Wave2PhaseAAudit`): `hausdorff_moment_width_le` on
  `Measure.dirac 0` vs `Measure.dirac 1` at `m = 1`,
  `fixed_poly_den_hausdorff_collapse` on `Measure.dirac 0` showing `n ≥ max n₀ 1`
  is sharp, and `fiveExp 2 = 1 ∧ fiveExp 3 = 2` spanning the sign flip and
  exponent jump.
- **I2 (implemented):** Added explicit scope notes to the module docstrings of
  `HausdorffChebyshev.lean` and `HausdorffLeibnizCollapse.lean` distinguishing
  their formalized integral-moment / elementary `n ≥ max n₀ 1` scope from the
  unformalized Hausdorff representation theorem and complex Blaschke extension.
- **I3–I4 (deferred to later optional cleanup):** Explicit `Int.fract` denominator
  bridge and unused `_hm` binder in `abs_eval_shiftedMonicChebyshev_le`.
- **Q1 (resolved by caller receipts below):** `lake build PiDisjunctivity`
  (7,333 jobs) and `lake env lean Test.lean` (including all 11 `#guard_msgs`
  `#print axioms` audits confirming strictly `[propext, Classical.choice, Quot.sound]`,
  full `mathlibStandardSet` linters, and all new I1 boundary checks) both exited
  `0` with **0 errors and 0 warnings**.


## Wave-2 Priority 3 Phase B Lean 4 review — 2026-12-23

Independent read-only adversarial Lean proof subagent (`Wave-2 Phase B Lean 4
Adversarial Reviewer`, fresh context reading `AGENTS.md`, `docs/gemini-review.md`,
`docs/code-reviews/lean-adversarial-review-prompt.md`,
`docs/m4-multiprime-bbp-dynamics.md` §§3.1–3.2, `PiDisjunctivity/Definitions.lean`,
`PiDisjunctivity/Digits.lean`, `PiDisjunctivity/Conjectures.lean`,
`lakefile.toml`, `PiDisjunctivity.lean`, `Test.lean`, and all 7 new Phase B
Lean files in `PiDisjunctivity/Stoneham/` totaling 7,179 LOC) audited Wave-2
Priority 3 Phase B against baseline `656ddf3`.

Verdict: **PASS — 0 defects (D: none) on static mathematical and trust review.**
All seven Phase B modules (`Normality.lean` 896 LOC, `DivisorBound.lean` 299
LOC, `WeylDifferencing.lean` 1,376 LOC, `SimultaneousLTE.lean` 947 LOC,
`MultiPrimeExpSum.lean` 785 LOC, `SmoothBBPNormal.lean` 1,285 LOC,
`MultiStonehamNormal.lean` 1,591 LOC) faithfully formalize Cycle 5 Theorems A,
B(1), and B(2) directly against Mathlib `v4.37.0-rc1` and
`PiDisjunctivity.IsDisjunctive`, with exact quantifier order, non-vacuous
hypotheses, odd-base `p = 2 ∈ S` and prime-order resonance handling, zero
`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`set_option`,
SPDX MIT / `Adam Feuer` headers, zero line-length violations (`≤ 100`), and
`PiDisjunctivity/Conjectures.lean` completely untouched (`V` remains open at
`0%`).

- **D: none.**
- **I1 (deferred to later optional cleanup):** Consolidate ~350 lines of
  private helpers (`eCircle` algebraic/Lipschitz lemmas, interval-partition
  lemmas, ultrametric rational-denominator lemmas, `nat_add_one_le_two_pow`)
  duplicated across `Stoneham/` modules.
- **I2 (implemented):** Added concrete odd-base `b = 3, S = {2, 7}` examples in
  `Test.lean` (`Wave2PhaseBAudit`) exercising `p = 2 ∈ S` and prime-order
  resonance `2 ∣ ord_7(3) = 6` (`isNormalInBase_smoothBBP`,
  `isDisjunctive_smoothBBP`, `incomplete_geom_expSum_power_saving_Ico`), plus
  5 additional `#guard_msgs in #print axioms` audits (`modOne_crt_decomp`,
  `leading_den_bounds`, `incomplete_geom_expSum_power_saving_Ico`,
  `isNormalInBase_stonehamConst`, `isDisjunctive_stonehamConst`), bringing
  `Wave2PhaseBAudit` to 11 concrete instantiations and 20 axiom guards.
- **I3 (deferred to later optional cleanup):** Minor unused-parameter/naming
  polish (`_hZ` in `sum_min_inv_dist_exact_rat`, `_hb` in `smoothBBP_nonneg`,
  `sum_prodTupleCount_bound` naming).
- **Q1 (resolved by caller receipts):** Fresh `lake build PiDisjunctivity`
  (7,589 jobs) and `lake env lean Test.lean` (including all 20 `Wave2PhaseBAudit`
  `#guard_msgs in #print axioms` confirming strictly
  `[propext, Classical.choice, Quot.sound]`, full `mathlibStandardSet` linters,
  and all 11 concrete instantiations including `b = 3, S = {2, 7}`), plus
  `check_docs.py`, `unittest`, and `git diff --check`, all exited `0` with
  **0 errors and 0 warnings**.


## Refactor `I1` and Wave-2 Priority 3 Phase C Lean 4 review — 2026-12-23

Independent read-only adversarial Lean proof subagent (`Refactor I1 & Phase C
Adversarial Lean Reviewer`, fresh context reading `AGENTS.md`,
`docs/gemini-review.md`, `docs/code-reviews/lean-adversarial-review-prompt.md`,
`docs/m4-adelic-wall-c.md` §1.3, `docs/m4-rational-orbit-rigidity.md` §§1.1–1.2,
`docs/m4-global-rigidity-collapse.md` §1.1, `PiDisjunctivity/Definitions.lean`,
`PiDisjunctivity/Conjectures.lean`, `PiDisjunctivity.lean`, `Test.lean`, all
`PiDisjunctivity/Stoneham/` Refactor `I1` diffs including `PlateauHelpers.lean`,
and all 3 new Phase C Lean modules totaling 5,752 LOC) audited Refactor `I1`
and Phase C against baseline `a8b500a`.

Initial verdict: **mathematically `PASS`, style-blocked `FAIL` (1 low-severity
style defect D1, 0 mathematical/soundness/policy defects).**
Focused recheck verdict after repairs: **`PASS` — 0 defects remaining, 0 new
defects.**

- **D1 (repaired & verified):** Wrapped all 47 flagged lines in
  `PlateauHelpers.lean` (7), `SmoothBBPNormal.lean` (L260),
  `WallCAvoidingModels.lean` (7), and `TwoAdicSmoothCountermodel.lean` (32) so
  that every code/doc line across all 12 in-scope files is `≤ 100` in both
  Unicode characters and UTF-8 bytes (0 violations remaining).
- **I1 (implemented & verified):** Strengthened
  `twoAdicSmoothCountermodel_theorem (r K : ℕ) (hK : 1 ≤ K)` to quantify `∀ b`
  uniformly inside both `∃ C` clauses (covering `mahlerB`, `mahlerG`, and
  `mahlerOrbitRat` with a single uniform `Cden`), and added 7 concrete `example`
  instantiations + 4 `#guard_msgs in #print axioms` guards
  (`wallCFKernel_nonneg`, `dipolePartialSumRat_den_odd_and_poly`,
  `mahlerB_den_odd_and_poly`, `mahlerOrbitRat_den_odd_and_poly`) in
  `Test.lean` (`Wave2PhaseCAudit`, bringing Phase C to 30 axiom guards and 20
  concrete instantiations).
- **I2 + Q1.3 (implemented & verified):** Extracted public
  `theorem wallCFKernel_nonneg` in `WallCAvoidingModels.lean`, reused it in
  `wallCFModelRat_pos` and `wallCFModelRat_strictAnti`, and removed unused
  `import Mathlib.Data.Nat.Factorization.Basic`.
- **I3 (implemented & verified):** Added the standard scope disclaimer sentence
  to `TwoAdicSmoothCountermodel.lean`'s module docstring confirming zero claim
  on `Real.pi` or `PiHexadecimalDisjunctivity`.
- **I4 (deferred to possible later work):** Optional future deduplication of
  the shared `t_n, f_n` base forcing across Phase C1–C3.
- **Q1 (resolved by caller receipts & focused recheck):** Fresh
  `lake build PiDisjunctivity` (`7,599` jobs), `lake env lean Test.lean`
  (263 repo-wide `#guard_msgs in #print axioms` guards, all strictly
  `[propext, Classical.choice, Quot.sound]`), `check_docs.py` (`103` tracked
  Markdown files including `docs/standalone-paper-draft.md`), `unittest`
  (`38/38`), and `git diff --check` all exited `0` with **0 errors and 0
  warnings**. `PiDisjunctivity/Conjectures.lean` remains completely untouched.

## Research process adoption

2026-12-24 · Documentation-only update to M4 strategy and execution, including
the distinction between discovery history and proposed method. No proof change,
research authorization or effectiveness claim.

**Scope and procedure.** Codex subagent `/root/strategy_review` under the
[replacement procedure](../gemini-review.md#current-user-directed-reviewer-replacement).
Baseline `5a2354ddd32ac4e65494eeeb59fba8ea53cd2ae9` on `feature/attempt-10`.
Both guides at that revision, [strategy](../code-reviews/lean-proof-strategy-and-tooling-review.md)
and [Lean](../code-reviews/lean-adversarial-review-prompt.md). The prepared
index patch covers `AGENTS.md`, `README.md` and these paths under `docs/`
for both passes. Subsequent review and publication receipts are caller records.

```text
agy-reports/m4-continuation-review.md
handoff-template.md
m4-cross-field-discovery-program.md
m4-handoff.md
meta-proof-plan.md
meta/Frontier-Meta-Proving.md
meta/README.md
meta/meta-proving-strategy-briefing.md
proof-attempt-session-prompt.md
proof-plan.md
proof-workflow.md
research-log.md
session-prompts.md
tools/Proof-Ledger.md
```

**Initial review completed.** Full response follows.

> **Verdict.** The 16-file patch implements a coherent research process. Its archive, review cadence, and handoffs preserve authorization and acceptance boundaries. V still requires arbitrarily late visits of the zero-initialized recurrence at index `n+1` for every admissible real interval. No proof advance is claimed.
>
> **Defects.** None found.
>
> **Nonblocking improvements.**
>
> - **I1.** `docs/meta-proof-plan.md:186–197` moves from rational entries to permitted shifts without identifying the change of route. Label the latter as a separate dyadic test and link `dyadic_frozen_prefix_hit_transfer`. Its one-hit premise has a restricted shift and margin, whereas the rational-entry equivalence quantifies over all thresholds. This would make the worked example easier to reuse correctly.
> - **I2.** `docs/proof-workflow.md:104` records a repair and its result. Add the provisional decision before repair to that same line. This would support the comparison required by `docs/meta-proof-plan.md:345–348` without relying on retrospective reconstruction.
>
> **Open questions.** None blocking. Process effectiveness is explicitly unmeasured and scheduled for evaluation.
>
> **Coverage.** Read the complete supplied diff and inventory at `5a2354d`, verified patch SHA-256 `dec36a5f825d801fc789641e6141dfab46c05fc8d888b68341069e4e0ecfcbf1`, and read `AGENTS.md`, `docs/gemini-review.md` and both `docs/code-reviews/lean-*.md` guides in full. Inspected the current prompt, contract, relevant Lean source statements and audit locations. The 116-file documentation check, 38 tests and whitespace checks are caller receipts. No independent builds, probes or external source checks.

**Dispositions.** Implemented I1 in the [worked decision](../meta-proof-plan.md#worked-decision-for-π)
with the exact dyadic shift and margin, separating the seed and entry results.
Implemented I2 in the [receipt](../proof-workflow.md#cycle-procedure-and-compact-receipt)
so the initial decision is recorded before the change.

**Focused recheck completed.** Full response from the same reviewer follows.

> **Verdict.** I1 and I2 are resolved. The dyadic example preserves the permitted shift, one-sided margin, recurrence offset, and need for arbitrarily large anchors. The paper comparison defeats the proposed inference while V remains open. The receipt now captures the decision before repair or synthesis. The review record accurately preserves both findings and dispositions.
>
> **Defects.** None.
>
> **Nonblocking improvements.** None remaining.
>
> **Open questions.** None for acceptance. Process effectiveness remains unmeasured.
>
> **Coverage.** Verified patch `19ca2ef0fe1d9ebea65b14a8a49d653252a46dcb2c2a13a60ff017290f8fee79` against the initial 16-file review at `5a2354d`. Applied the same four fully read guides and inspected the complete delta, dyadic declarations, comparison argument and receipt. Documentation, unit and whitespace checks are caller receipts. No independent builds, probes or external checks.

**Cycle summary.** No defects, two improvements implemented and rechecked,
no open acceptance questions. Two complete responses, elapsed time unmeasured.
The caller checked [Alpöge's account](https://alpo.ge/remark.pdf) and
[Rubinstein's outline](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf)
for the historical example. No independent reconstruction of that proof.

## Carbon supervision and Astra collaboration

2026-12-24 · Documentation and process change only. The current Codex
session implements the instructions for later Carbon-supervised research.

**Independent reviewer.** `/root/cross_model_review`, `gpt-6.3-astra`, fresh
context without author conversation. Baseline
`4ab8f5215f0607b6a07f3f57cb7fd1c741545647` on `feature/attempt-10`.
Initial guides at baseline. The initial scoped index patch comprised
`AGENTS.md`, `GEMINI.md`, `README.md` and the following files under `docs/`.

```text
agy-reports/m4-continuation-review.md
gemini-review.md
handoff-template.md
m4-handoff.md
meta-proof-plan.md
process-tools.md
proof-attempt-session-prompt.md
proof-blueprint.md
proof-plan.md
proof-workflow.md
research-log.md
session-prompts.md
```

**Initial review completed.** Full response follows.

> **Verdict** — Accept the documentation change. The 15-file patch at `4ab8f521` separates Carbon’s supervision from optional Astra advice and mandatory independent Astra review. An unavailable adviser permits a local assessment. An unavailable reviewer blocks acceptance and publication. The V contract and its open status are unchanged. The proposed first-nine-cycle evaluation can inform whether consultations justify their cost. No effectiveness gain has been demonstrated.
>
> **Defects** — None.
>
> **Nonblocking improvements**
>
> - **I1** — `docs/session-prompts.md:63–74` preserves a “refill condition” whose definition appears only in the archived prompt at lines 103–104. For a self-contained restart, spell out that the tracker must show the applicable user-redeemed or scheduled refill before a first block, and an ongoing block uses its original verified baseline. Keep the new-window authorization requirement. This small current-scope clarification would reduce reliance on archived instructions. The existing closed-block and new-window rules already preclude fresh spending from the historical trial. Suggested wording is untested.
>
> **Open questions or missing evidence** — None affecting documentation acceptance.
>
> **Coverage and limits** — I read `AGENTS.md`, `docs/gemini-review.md`, both full guides `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` and `docs/code-reviews/lean-adversarial-review-prompt.md`, the inventory and complete patch, and relevant plan, workflow, usage and handoff context. I independently checked the supplied patch SHA-256 `e9fc64954e01f39285553dd7c3b1a79d55886f6de764c57a4acacb45ea9cfdfb`. The caller reported successful documentation checks across 117 tracked Markdown files, 38 passing tests and both Git whitespace checks. I did not rerun them, access meters, exercise model routing, run Lean or conduct research. No Lean changes were present.

**Disposition.** I1 implemented in the active prompt. It now states how to
check the first refill and resume against the verified baseline. The recheck
also covers the two guide introductions updated to use the current reviewer
role. These bring the scope to 17 files. Subsequent evidence and publication
receipts are caller records.

**Focused recheck completed.** Same reviewer. Updated guides by SHA-256
under `docs/code-reviews/` were `lean-adversarial-review-prompt.md`
(`5e1ed89a9548069129a6ca36272679c7f608b255767dc656e92363937c89e289`)
and `lean-proof-strategy-and-tooling-review.md`
(`01bfcae91c73174f7a6b7c88aac7df8174e4283db5b7d8ae580fcd6963b7c251`).
Full response follows.

> **Verdict** — Accept the revised 17-file documentation patch at `4ab8f521`. Both guides now defer to the independent review procedure for read-only permissions. The recorded initial response and disposition match the review.
>
> **Defects** — None.
>
> **Nonblocking improvements** — I1 resolved in `docs/session-prompts.md:63–71`. The active prompt states the first-block refill condition and preserves the original verified baseline on resumption, with no automatic renewal. No new improvements.
>
> **Open questions or missing evidence** — None affecting documentation acceptance.
>
> **Coverage and limits** — I compared the complete delta against the initial packet, verified SHA-256 `fec8da935968539a584889c3208511f6c58095044290a25de41736948ae159ab`, and read both revised guides in full under `AGENTS.md` and `docs/gemini-review.md`. The caller reported successful checks of 117 Markdown files, 38 tests, whitespace, prompt archive and links, active question, V statement, trust and persistence. I did not rerun checks, exercise model routing or metering, or verify model identity independently. No Lean changes or research results were under review.

**Cycle summary.** Two complete responses. No defects, one improvement
implemented and rechecked, no open questions affecting acceptance. Elapsed
times unmeasured. The model designation records the caller's explicit selection.
No Carbon invocation or end-to-end cross-provider trial took place.

## Research cycle 1 — 2026-12-25

2026-12-25 · Mixed Lean + mathematical paper/strategy update for Research Cycle 1
on `feature/attempt-11` (`DyadicComparison.lean` bidirectional equivalences and
`V` reduction; Models I & II and 4-stratum Wall-C dyadic-anchor rigidity in
`m4-fourier-windows.md`; route/status updates). `V` and `PiHexadecimalDisjunctivity`
remain open.

**Independent reviewer.** Fresh, uninvolved `gpt-6.3-astra` contexts
(initial review `01a2aad8-2af1-7b31-ab9a-096d6a862dc2`, duration 2m39s; first
focused recheck `01a2aae0-5adf-74c1-9785-eff2271bf74c`, duration 1m24s; both
ephemeral read-only sessions distinct from exploration helper
`01a2aacd-a1ae-76c0-9ea9-d964d33fc5fa`). Baseline
`390028096217bf402e9f297d81bef661b782f8d3` on `feature/attempt-11`. All four
guides supplied in full at `3900280`: `AGENTS.md` (`196eaccb...`),
`docs/gemini-review.md`,
[Lean proof guide](../code-reviews/lean-adversarial-review-prompt.md)
(`5e1ed89a...`), and
[strategy/tooling guide](../code-reviews/lean-proof-strategy-and-tooling-review.md)
(`01bfcae9...`). Initial 7-file index patch
`/tmp/pi-m4-cycle1-review-20261225/diff.patch`
(SHA-256 `1b34b7774333af87a1f99c04f972ef8acf40f6c93ad391cdeed0eb8f7c422f7a`,
53,696 bytes).

**Initial review completed.** Verbatim full response follows
(`/tmp/pi-m4-cycle1-review-20261225/review_response.md`).

> ## 1. Verdict
>
> **Changes requested before acceptance.** The six Lean declarations establish the advertised transfers, cofinal equivalences and conditional reduction to `V`. I found no defect in their mathematical contracts, indexing, endpoint handling or supplied axiom audits.
>
> The paper-level results have substantial value, including a repairable Wall-C rigidity argument. However, the patch contains incorrect strength comparisons, unsupported countermodel claims, and a defective denominator estimate. These affect the recorded research conclusions and route decision. M4, `V`, `Hπ` and `PiHexadecimalDisjunctivity` correctly remain open.
>
> ## 2. Defects
>
> ### D1 — High. Sparse visitation and normality are incomparable
>
> **Location:** `docs/m4-fourier-windows.md`, §1, final paragraph. Also `docs/proof-plan.md:585` and `docs/research-log.md`, Cycle 1, After and Decision.
>
> The assertion that sparse-window visitation is strictly stronger than global normality is false for general base-16 orbits.
>
> The proposed normal-number construction establishes that normality need not imply sparse visitation. The converse fails as well.
>
> Enumerate every finite hexadecimal word infinitely often. Choose successively larger admissible anchors with \(h=1,v=0\), and insert each word starting at digit \(2^s+s+3+1\). Choose the anchors sufficiently far apart that the inserted digits have density zero. Set all remaining digits to zero.
>
> This produces an irrational number with cofinal sparse-window visitation and zero-digit frequency one. It is disjunctive and nonnormal.
>
> The correct general relationship is
>
> - Sparse visitation strictly implies unrestricted late visitation.
> - Normality implies unrestricted late visitation.
> - Sparse visitation and normality are incomparable.
>
> No separation for the fixed number π follows from these constructions.
>
> **Repair:** Correct all three records and retain the justified strategic conclusion that global normality alone cannot supply the selected-time premise. The mathematical counterexample above requires no computational assumption.
>
> ### D2 — High. Model II's claimed forcing-denominator exponent fails under overlapping dipoles
>
> **Location:** `docs/m4-fourier-windows.md`, §2, Model II, second bullet. Also `docs/research-log.md`, Cycle 1, After 2.
>
> Write \(d=2K+4\) and \(r(m)=\lceil d\log_{16}(m+2)\rceil\). The claimed denominator bound \(O(n^{13+d})\) accounts for one dipole denominator per forcing index. An index can receive contributions with two different spans.
>
> In particular, choose \(K=14\), so \(d=32\), and take
>
> \[
> n=\lfloor16^{\ell+7/32}\rfloor-2,\qquad r=32\ell+7.
> \]
>
> For sufficiently large \(\ell\), these indices lie strictly inside the permitted second halves of dyadic blocks. We have \(r(n)=r\) and \(r(n+r+1)=r+1\).
>
> Assign weight one at both endpoints \(m=n\) and \(m=n+r+1\), with other nearby weights zero. The perturbation at index \(n\) is
>
> \[
> \frac1{16^r+1}+\frac1{16^{r+1}+1}.
> \]
>
> The two denominators are coprime, since their gcd divides 15 and \(16^r+1\equiv2\pmod{15}\). Their sum therefore has reduced denominator \(\Theta(n^{64})\).
>
> Adding \(F(n)\), whose denominator is \(O(n^{13})\), leaves a reduced denominator at least \(\Omega(n^{51})\). This contradicts the advertised \(O(n^{45})\) bound. Such local choices can coexist with the Branch 2 word construction at other indices.
>
> Oddness and a weaker polynomial bound survive.
>
> **Repair:** Use a constant span throughout each dyadic block, for example \(\lceil d\log_{16}(2^{s+1}+2)\rceil\), and retain the interior support restriction. This gives one dipole denominator per affected index and preserves the intended decay scale. Recheck both branches and monotonicity with the revised span. This repair is untested.
>
> ### D3 — High. Model II's transcendence and irrationality-exponent claims lack a proof
>
> **Location:** `docs/m4-fourier-windows.md`, §2, Model II, Branch 1. Also `docs/research-log.md`, After 2.
>
> The restricted Thue–Morse digit stream has arbitrarily long zero runs and infinitely many nonzero digits, which establishes irrationality. The text additionally asserts transcendence and \(\mu(C^{\mathrm{hyb}})=2\) on the strength of a bounded active-gap ratio.
>
> That inference is unsupported. Bounded ratios of successive nonzero digit positions do not control arbitrary rational approximations. For example, a nonperiodic digit stream consisting of ones with isolated changes to twos at factorial positions has bounded active-gap ratio and admits Liouville approximations by eventually constant truncations.
>
> Moreover, the restriction to blocks with logarithmically varying endpoints requires justification before applying any theorem about the ordinary Thue–Morse constant.
>
> **Repair:** Retain irrationality and remove transcendence and the exact exponent from the accepted claims, unless an applicable theorem or complete proof is supplied. The irrational-sum counterexample does not require those strengthenings.
>
> ### D4 — High. Model I's interpolation estimate does not imply positivity at every index
>
> **Location:** `docs/m4-fourier-windows.md`, §2, Model I. Also `docs/research-log.md`, After 2.
>
> Writing the interpolation error as \(u_n\) gives
>
> \[
> c_n^*=A(n)+u_n-16u_{n-1}.
> \]
>
> The asymptotic estimate establishes eventual positivity. It does not establish the stated positivity for every \(n\ge1\).
>
> A separating example already occurs at initialization. We have \(Q_0=15\). Take \(p_0=49\), which is coprime to 15 and satisfies the very loose stated interpolation bound at zero. For a target near \(3+1/15\), an accurate permitted choice at index one has \(W_1<50\), whereas \(16W_0=784/15>52\). Consequently \(c_1^*<0\).
>
> This refutes the sufficiency of the given numerator-selection rule. It does not refute existence of a suitable sequence.
>
> **Repair:** Give an explicit compatible construction for the finite initial segment, followed by a quantitative threshold beyond which the interpolation bounds force positivity. Verify the transition coefficient and preserve the exact denominators. The existing checker does not perform this check.
>
> ### D5 — High. Model I omits the signed error argument required for exact `(DS)`
>
> **Location:** `docs/m4-fourier-windows.md`, §2, Model I.
>
> The perturbed tail is \(E_N^*=E_N-u_N\). Hence its shifted shadow error is
>
> \[
> \epsilon^*=\epsilon+16^ju_N.
> \]
>
> The supplied comparison against \((8N)^{-4h}\) establishes a small perturbation. To obtain the original strict `(DS)` contract one needs both
>
> \[
> 0<\epsilon+16^ju_N<2^{-s/4}.
> \]
>
> The original strict inequalities alone give neither a quantitative lower bound on \(\epsilon\) nor a quantitative gap below the upper bound. The proof supplies no directional selection of \(u_N\) or uniform slack estimate that closes this step.
>
> **Repair:** Choose coprime numerators on a specified side of the target and prove the corresponding remaining margin uniformly over all admissible \(h,v\). Alternatively, supply explicit two-sided slack estimates. Address any finite exceptional anchors if claiming the original contract for every \(s\ge32\).
>
> ### D6 — Medium. The Wall-C proof contains false divisibility statements and an inconsistent stratum partition
>
> **Location:** `docs/m4-fourier-windows.md`, §3, proof, first two bullets and introductory partition.
>
> A denominator belonging to stratum \(a'>a\) is divisible by \(2^{a'}\). The text incorrectly asserts divisibility by \(2^{a'+1}\). For example, \(8n+2\) is never divisible by four.
>
> The preliminary split of the multiples of eight into higher strata also contradicts the subsequent correct observation that all such offsets belong to the single shift orbit of eight. The statement that \(n+u\) is always in \((2^{s-1},2^s]\) is false, including at \(n=0,u=1\).
>
> **The rigidity theorem itself survives these errors.** Use exactly four strata indexed by \(\min(v_2(r),3)\). For a higher stratum, divisibility by \(p\) would imply
>
> \[
> 8n+r\ge 2^{a+1}p>8N+8B
> \]
>
> with the stated band margin. For stratum three only the selected equation \(n+u=p\) needs to lie in the permitted index range.
>
> **Repair:** Replace the inconsistent preliminary discussion with that four-stratum argument. Explicitly set \(n_0=(2^ap-r_0)/8\) and \(n_k=n_0-k\), which explains the factor \(16^k\) in the invariant. This is a paper-proof correction, independently reconstructed here.
>
> ### D7 — Medium. The strategy record overgeneralizes rigidity and misstates sparse-window size
>
> **Location:** `docs/proof-plan.md:585`, `docs/research-log.md`, Repair or synthesis and Decision.
>
> The rigidity proof concerns the finite simple-pole family
>
> \[
> R(n)=\sum_{r=1}^{8B}\frac{c_r}{8n+r}.
> \]
>
> The plan says it rules out integer anchor sums for nonzero \(R\in\mathbb Q(n)\). Literally that is false. The constant rational function \(R=1\) has integer weighted partial sums at every anchor. Arbitrary rational functions are outside the proved family.
>
> The plan and log also replace the correctly derived window size by \(\Theta((\log\log Q)^2)\), losing an unbounded divisor. The correct expression is
>
> \[
> \Theta\!\left(\frac{(\log\log Q)^2}{\log\log\log Q}\right).
> \]
>
> Finally, linear-length windows alone do not imply equivalence with unrestricted visitation. For example, dyadic windows of length \(N/2\) leave arbitrarily long complementary gaps in which all required words could occur.
>
> **Repair:** Restrict rigidity claims to the proved pole family, restore the missing divisor, and make coverage of sufficiently late indices or another independently proved visitation bridge an explicit requirement of the Cycle 2 proposal.
>
> ### D8 — Medium. Model II omits the argument connecting its word weights to the claimed conclusions
>
> **Location:** `docs/m4-fourier-windows.md`, §2, Model II, both branches.
>
> The integer-collapse identity is correct. Additional steps are needed for the advertised global properties.
>
> - Branch 1 needs a uniform bound on the sum of all simultaneously active dipoles. Each contributes less than \(16^{n-m}\) at index \(n<m\), giving a total below \(1/15\) for binary weights. Combine this with the actual uniform bounds on the fractional phases of \(F\).
> - Branch 2 needs to account for addition of \(32/21\) to the digit stream, including carries. A direct remedy is to prescribe sufficiently long interior digit cylinders after translating the target by the appropriate rational orbit phase. Alternatively, justify preservation of disjunctivity under rational translation.
> - Strict \(K\)-monotonicity needs a lower bound for the alternating differences of \(F\), together with an upper bound for the overlapping perturbations. The finite single-dipole check does not provide this argument.
>
> **Repair:** Include these estimates and the quantifier order for choosing the support threshold for each fixed \(K\). The constructions appear repairable, but the complete conjunction of properties is not established as written.
>
> ## 3. Nonblocking improvements
>
> ### I1 — Add a discriminating forward orbit boundary audit
>
> **Location:** `Test.lean:2382–2492`.
>
> The two concrete examples correctly instantiate the reverse transfers. Add a corresponding application of `dyadic_pi_orbit_hit_of_frozen_prefix` at \(s=128,h=1,v=8,j=139\), with target \((0,1)\).
>
> This would exercise the forward subtraction sign, inclusive admissibility endpoint and pure-orbit index directly. The full-type check already protects the signature. This is a low-cost additional interface check, unrun here.
>
> ### I2 — Make the telescoping and exceptional-prime steps explicit
>
> **Location:** `docs/m4-fourier-windows.md`, §3.
>
> For each orbit write \(c_k=c_{r+8k}\). Define \(t_{B-1}=0\) and solve backwards using \(t_{k-1}=16t_k-c_k\). The remaining first equation \(c_0=16t_0\) is exactly the vanishing invariant.
>
> This produces \(T\) with offsets at most \(8(B-1)\), which makes the claimed support of the boundary denominators transparent. Also state that the excluded \(O(Bs)\) primes have total logarithmic weight \(O(Bs^2)=o(2^s)\) for fixed \(B\). Both additions make the prime-compression argument easier to audit.
>
> ### I3 — Align the checker descriptions with their actual coverage
>
> **Location:** `docs/m4-fourier-windows.md`, §4, and the supplied frozen checker descriptions.
>
> Checker 1 uses \(n=0,\ldots,60\), a single target near \(1/8\), miniature blockwise spans, and an isolated monotonicity fixture. Its introductory text describes broader coverage, including a margin check absent from `main()`.
>
> The numerical receipt in §4 is substantially more accurate. Preserve the frozen evidence and explicitly record the fixture limitations, especially that `max_gap=64` is the largest observed search offset for the chosen targets.
>
> ### I4 — Retain the sparse equivalence while narrowing the strategic suspension
>
> **Location:** `docs/proof-plan.md:585`.
>
> Suspending searches relying only on the shared comparison properties is reasonable once the countermodels are repaired. The evidence does not establish that every useful new distinguishing mechanism must belong to the Wall-C family.
>
> Use the discovery of an independently justified property distinguishing the actual BBP prefix from the countermodels as the reopening criterion. Wall-C is a reasonable candidate. This avoids prematurely excluding other mechanisms without requiring another research cycle now.
>
> ## 4. Open questions or missing evidence
>
> ### Q1 — Exact inherited `(17-Grid)` contract and its distribution across anchors
>
> **Location:** `docs/m4-fourier-windows.md`, §2, Models I and II.
>
> The supplied Lean context establishes existence of arbitrarily large compatible anchors for actual BBP prefixes. The full inherited paper definitions and corresponding statements for \(F\) are absent.
>
> For Model I, equal reduced denominators preserve the multiplicative order. The translated-grid conclusion also needs the appropriate unit argument for the changed numerator. For Model II, exact integer collapse immediately preserves the full fractional orbit at each anchor.
>
> **Smallest check:** Supply the precise earlier `(17-Grid)` proposition and its denominator-only or numerator-dependent hypotheses, together with the inherited result for \(F\). This determines whether the claimed quantifier strength is justified. Acceptance of the complete countermodel claim depends on it.
>
> ### Q2 — Quantitative inherited shadow and avoidance bounds for \(F\)
>
> **Location:** `docs/m4-fourier-windows.md`, §2, Model II.
>
> The paper invokes \(\mu_F([9/8,2])>0\) and a positive uniform remainder bound without supplying the relevant preceding argument. The exact estimate required for the finitely many earlier anchors also depends on the original strict shadow margins.
>
> **Smallest check:** Supply the earlier remainder representation, the uniform phase bounds for \(F\), and the strict `(DS)` statement being inherited. Confirm that the support threshold works simultaneously for all affected anchors and admissible shifts. This affects the claimed permanent avoidance and full `(DS)` inheritance.
>
> ### Q3 — Model I's selected Cantor target with irrationality exponent two
>
> **Location:** `docs/m4-fourier-windows.md`, §2, Model I.
>
> If the text means that an appropriate target of exponent two exists in the indicated Cantor set, it needs an existence result or construction. If it means every irrational member has exponent two, that assertion is false by sparse modifications of a constant permitted digit sequence.
>
> **Smallest check:** Identify the intended existential statement and supply an applicable result, or remove the exponent claim. Irrationality alone suffices for the stated primary separation.
>
> ## 5. Coverage and limitations
>
> ### Independent mathematical checks
>
> | Obligation | Assessment |
> |---|---|
> | Forward pure-orbit transfer | Sound. Subtracting \(\epsilon\) preserves both strict endpoints because \(0<\epsilon<e_s\). |
> | Reverse recurrence transfer | Sound. The displacement is \(\eta=\epsilon+E_{N+j}\), with \(0<\eta<e_s\). |
> | Reverse pure-orbit transfer | Sound. The upper margin \(2^{-s/4}\) suffices for adding \(\epsilon\). |
> | Fractional-part wrap-around | Sound. Each proposed representative is proved in \([0,1)\) before applying `Int.fract_eq_iff`. |
> | Cofinal equivalences | Sound. The interval and lower threshold precede the common witnesses \(s,h,v\). The middle-third argument supplies the required strict margins. |
> | Reduction to `V` | Sound. The witness is \(n=2^s+j\ge N\), and the recurrence is evaluated at \(n+1\). The placement premise remains open. |
> | Model I | Coprime interpolation and asymptotic approximation are credible. D4–D5 and Q1–Q3 limit the complete claim. |
> | Model II | Exact integer collapse is sound. D2–D3 and D8 prevent acceptance of all advertised properties. |
> | Wall-C rigidity | The central four-stratum argument is mathematically sound after D6. The bounded-denominator conclusion follows from the rational separation bound and eventual nonvanishing of a nonzero rational function tending to zero. |
>
> I independently checked the prime-band isolation mechanism, the sign and factor \(16^k\) in the residue invariant, the finite boundary support, the use of PNT in fixed progressions, and the final rational separation argument. The finite fixtures support examples of the mechanism. They do not establish its asymptotic conclusion.
>
> ### Scope and guides
>
> Reviewed the supplied seven-file index patch against baseline `390028096217bf402e9f297d81bef661b782f8d3`, branch `feature/attempt-11`, identified by the caller as 53,696 bytes with SHA-256
>
> `1b34b7774333af87a1f99c04f972ef8acf40f6c93ad391cdeed0eb8f7c422f7a`.
>
> Read and applied all four supplied guides in full at baseline `3900280`:
>
> - `AGENTS.md`
> - `docs/gemini-review.md`
> - `docs/code-reviews/lean-adversarial-review-prompt.md`
> - `docs/code-reviews/lean-proof-strategy-and-tooling-review.md`
>
> Applied the Lean guide to both Lean files and both guides to the mathematical arguments and strategic records.
>
> ### Verification limits
>
> This was a read-only review of the supplied packet. I inspected the complete post-change Lean module, changed tests, documentation diff, both Python scripts and their receipts. I performed independent mathematical reconstruction and counterexample analysis.
>
> I did not execute commands, recompute hashes, inspect the checkout, run Lean or Python, access meters, contact services, modify files or mutate Git. The reported build, guarded axioms, documentation checks, unit tests, whitespace checks and exact rational executions remain caller receipts. Proposed repairs have not been executed.
>
> **Disposition:** The Lean results are supported within the supplied evidence. Acceptance of the combined Cycle 1 patch should remain blocked pending correction and focused re-review of the substantive paper and strategy findings. The review establishes no new proof of `V` or π disjunctivity.

**Caller dispositions after initial review (`D1–D8`, `I1–I4`, `Q1–Q3`):**

- **D1 — Implemented:** Corrected the general relationship (sparse `W`-visitation strictly implies `V` and is logically incomparable with global base-16 normality, with both separating directions explicit) in `docs/m4-fourier-windows.md` §1, `docs/proof-plan.md`, and `docs/research-log.md`.
- **D2 — Implemented:** Switched Model II in `docs/m4-fourier-windows.md` §2 and `docs/research-log.md` to the block-constant span `r_s = ⌈(2K + 4)(s + 1)/4⌉`, giving a single odd dipole denominator `16^(r_s) + 1 = Θ(n^(2K+4))` per index `n` and `den(c_n^hyb) = O(n^(13 + 2K + 4))`.
- **D3 — Implemented:** Replaced the unproved transcendence/`μ = 2` claim in Model II Branch 1 (`docs/m4-fourier-windows.md` §2, `docs/research-log.md`) with one sparse unit weight `w_(m_s) = 1` per block `s >= s_0(K)` (`m_(s+1) - m_s > 2^s -> infty`), giving irrationality of `32/21 + sum 16^(-m_s)`.
- **D4 — Implemented (refined under D9 below):** Set `W_n = bbpPartialSumRat n` for `0 <= n < N_0 = 2^(s_1)` with explicit quantitative bounds on `0 < xi* - pi` and `17 H_(n-1) / Q_(n-1) < A(n)/4`, establishing `c_n* > 0` for every `n >= 0`.
- **D5 — Implemented (refined under D9 below):** Specified one-sided lower coprime interpolation (`0 < delta_n <= H_n / Q_n`) and `0 < xi* - pi` bounded below `(c_A / 2) * 4^(-s_1) * 16^(-N_0 - s_1^2)` against `epsilon_A(2^s, j) >= c_A * 4^(-s)` across all `s >= 32`.
- **D6 — Implemented:** Rewrote the Wall-C rigidity proof in `docs/m4-fourier-windows.md` §3 directly over the four strata `a = min(v_2(r), 3) in (0, 1, 2, 3)` with explicit `n_0 = (2^a p - r_0)/8`, `n_k = n_0 - k`.
- **D7 — Implemented:** Restricted all rigidity summaries (`docs/proof-plan.md`, `docs/m4-handoff.md`, `docs/research-log.md`, `docs/m4-fourier-windows.md` §3) to `R(n) = ∑_{r=1}^{8B} c_r/(8n+r)`, restored `Θ((log log Q)² / log log log Q)`, and phrased Cycle 2 around unrestricted cofinal tail visitation `V`.
- **D8 — Implemented:** Added `0 <= sigma_n < 1/15` -> `y_(n+1)^hyb in (31/350, 62/105) subset (0, 3/4)` (Branch 1), `AffineOrbit.hitsOpenIntervals_late_rat_affine_iff` + `hitsOpenIntervals_late_fract_add_iff_of_tendsto_zero` (Branch 2), and `(-1)^i Delta^i F(n) >= c_K (n+1)^(-K-2)` vs. `O(n^(-2K-4))` (`docs/m4-fourier-windows.md` §2).
- **I1 — Implemented:** Added the concrete forward boundary instantiation of `dyadic_pi_orbit_hit_of_frozen_prefix` at `s = 128, h = 1, v = 8, j = 139`, target `(0, 1)` in `Test.lean`, verified by `lake env lean Test.lean` (exit 0).
- **I2 — Implemented:** Added the explicit backward recurrence `t_(B-1) = 0, t_(k-1) = 16 t_k - c_(r_0+8k)` and `O(B s^2) = o(2^s)` excluded-prime logarithmic weight bound to `docs/m4-fourier-windows.md` §3.
- **I3 — Implemented:** Recorded exact finite-fixture boundaries of `checker.py` in `docs/m4-fourier-windows.md` §4.
- **I4 — Implemented:** Updated `docs/proof-plan.md` and `docs/research-log.md` to reopen upon any independently justified property distinguishing actual BBP prefixes from Models I & II (naming Wall-C as a candidate).
- **Q1 — Implemented:** Cited `RationalHexOrbit.rational_period_grid_contract` on reduced `p_n / Q_n` for Model I and exact integer-collapse fractional-orbit equality with `F` for Model II (`docs/m4-fourier-windows.md` §2).
- **Q2 — Implemented:** Added `mu_F([9/8, 2]) >= 49/8192` -> `epsilon_F(2^s, j) >= (49/4096) * 4^(-s)` and `s_0(K) >= 64` simultaneous `(DS)` verification alongside `31/350 < y_(n+1)^F < 11/21` (`docs/m4-fourier-windows.md` §2).
- **Q3 — Implemented:** Removed the `mu = 2` Cantor-exponent parenthetical in Model I (`docs/m4-fourier-windows.md` §2).

**First focused recheck completed.** Revised 8-file index patch
`/tmp/pi-m4-cycle1-recheck-20261225/diff.patch` (SHA-256
`b8d409ed939b58b1533493d73f63d62929ba0e42b7cceca70357398b1b2b9863`,
74,546 bytes; session `01a2aae0-5adf-74c1-9785-eff2271bf74c`). Verbatim full
response follows (`/tmp/pi-m4-cycle1-recheck-20261225/recheck_response.md`).

> ## 1. Verdict
>
> **Changes requested before acceptance of the combined Cycle 1 patch.**
>
> The six Lean declarations remain mathematically sound within the supplied evidence. The new forward boundary audit correctly exercises the intended theorem. Model II's substantive repairs succeed, and the Wall-C rigidity theorem remains valid after a small correction to its final argument.
>
> Three defects remain in the revised packet. The most consequential is an unsupported compatibility condition in Model I's repaired target construction.
>
> | Prior items | Recheck result |
> |---|---|
> | D1–D3 | Resolved |
> | D4–D5 | Local estimates repaired. The complete Model I construction remains blocked by D9. |
> | D6–D8 | Resolved, with a separate Wall-C proof defect recorded as D10 |
> | I1–I4 | Implemented |
> | Q1–Q3 | Resolved for their stated questions |
>
> `V`, `Hπ`, M4 and `PiHexadecimalDisjunctivity` remain open. The corrected strategic conclusion about the insufficiency of shared comparison invariants is supported by Model II independently of Model I.
>
> ## 2. Defects
>
> ### D9 — High. Model I's target selection imposes incompatible or unproved digit constraints
>
> **Location** — `docs/m4-fourier-windows.md`, §2, Model I, Target selection and Verified conjunction. Also the D4–D5 dispositions in `docs/agy-reports/m4-continuation-review.md` and the Model I conclusion in `docs/research-log.md`.
>
> The repair requires an irrational target satisfying
>
> \[
> 0<\xi^*-\pi<
> \frac{c_A}{2}4^{-s_1}16^{-N_0-s_1^2},
> \qquad N_0=2^{s_1}.
> \]
>
> It simultaneously claims that the restricted tail avoids the target interval at every \(n\ge N_0\), or that the specified dyadic digit blocks can be prescribed starting at \(s_1\).
>
> Matching an arbitrarily long finite prefix of π establishes the required approximation. It does not establish either digit restriction starting at the already fixed \(N_0\).
>
> Indeed, writing \(x=\operatorname{fract}(16^{N_0}\pi)\), the construction requires
>
> \[
> \operatorname{fract}(16^{N_0}\xi^*)
>  =\operatorname{fract}(x+\eta),\qquad
> 0<\eta<\frac{c_A}{2}4^{-s_1}16^{-s_1^2}.
> \]
>
> A tail consisting entirely of digits \(1,2\) has fractional value in \([1/15,2/15]\). No supplied argument puts \(x\) sufficiently close to this interval. Prescribing the initial dyadic block of ones creates an analogous constraint.
>
> This is a missing existence argument for the actual fixed π. I do not claim that π violates the required condition.
>
> **What survives.** The one-sided interpolation sign is correct. The transition formula is correct, and the threshold suffices for the stated positivity estimates, using the next-index inequality to bound \(\delta_n\). The earlier-anchor shadow estimates also work for any target satisfying the closeness requirement.
>
> **Proposed repair, untested.** Separate the interpolation threshold from the digit-restriction threshold.
>
> 1. Fix \(s_1,N_0\) and the required approximation tolerance as written.
> 2. Choose a sufficiently long hexadecimal cylinder contained in the required right-hand neighborhood of π.
> 3. Start the restricted tail after that cylinder. For the dyadic-block version choose \(s_2>s_1\) sufficiently large that all prescribed blocks begin after the cylinder.
> 4. Claim avoidance and failure of selected placement only from the resulting later threshold onward. Preserve strict `(DS)` at every original anchor and positivity at every index.
>
> Eventual failure suffices to refute cofinal placement. Update the corresponding research and review records consistently.
>
> ### D10 — Medium. The final Wall-C argument uses a false lattice inclusion
>
> **Location** — `docs/m4-fourier-windows.md`, §3, final proof paragraph.
>
> The text infers from \(\operatorname{den}(W_N^R)\le D_0\) that
>
> \[
> T(N+1)\in\frac{1}{D_0\operatorname{den}(T(0))}\mathbb Z.
> \]
>
> A bounded denominator need not divide its upper bound. For example, a rational of denominator two has denominator at most three but need not belong to \(\frac13\mathbb Z\).
>
> The rigidity conclusion nevertheless follows from the existing identity. Set \(q_N=\operatorname{den}(W_N^R)\) and \(d=\operatorname{den}(T(0))\). Then
>
> \[
> T(N+1)\in\frac1{dq_N}\mathbb Z,
> \]
>
> so whenever nonzero,
>
> \[
> |T(N+1)|\ge\frac1{dq_N}\ge\frac1{dD_0}.
> \]
>
> This contradicts eventual nonvanishing and convergence to zero for a nonzero rational function \(T\).
>
> **Repair.** Replace the fixed-lattice assertion with the variable-denominator separation argument above. The rest of the four-stratum proof survives. This repair was independently reconstructed mathematically and has not been executed.
>
> ### D11 — Medium. The durable record misidentifies an abridged review as the full response
>
> **Location** — `docs/agy-reports/m4-continuation-review.md`, Research cycle 1, “Initial review completed. Full response follows.”
>
> The supplied original review and the inserted blockquote differ materially. The blockquote summarizes findings, omits supporting arguments and introduces repair details absent from the original response.
>
> For example, the original Q2 requests the inherited quantitative evidence. The recorded Q2 attributes the specific \(49/8192\) and \(49/4096\) bounds to the initial reviewer. Similarly, the recorded D5 includes the caller's subsequent construction.
>
> This violates the supplied review procedure's full-response retention requirement and obscures the distinction between reviewer recommendations and author repairs.
>
> **Repair.** Preserve the actual full initial response verbatim in the durable review record. Keep the item summaries and caller dispositions separately identified. Record the focused recheck and subsequent dispositions under the same procedure. Remove the premature assertion that all 15 items are resolved until the remaining defects are addressed.
>
> ## 3. Nonblocking improvements
>
> **None remaining or newly introduced.**
>
> All four earlier improvements are implemented.
>
> | ID | Verification |
> |---|---|
> | I1 | `Test.lean` explicitly applies `dyadic_pi_orbit_hit_of_frozen_prefix 128 1 8 139` with target `(0,1)` and the intended hypothesis. |
> | I2 | The backward telescoper recurrence, boundary support and exceptional-prime logarithmic weight are explicit and correct. |
> | I3 | §4 accurately limits the checker claims to the reported finite fixtures, including the observed search offset and isolated monotonicity fixture. |
> | I4 | The plan and log permit reopening through any independently justified distinguishing mechanism. Wall-C remains a candidate. |
>
> ## 4. Open questions or missing evidence
>
> **None remaining among Q1–Q3.** The separate Model I existence failure is recorded as D9.
>
> - **Q1 resolved.** The supplied denominator-grid context establishes the unit-numerator requirement. Model I preserves the relevant reduced denominator and coprimality, conditional on its construction. Model II preserves every shifted fractional phase at dyadic anchors by exact integer collapse, which directly transfers the inherited grid.
> - **Q2 resolved.** The positive-measure representation and phase bounds supply the previously missing evidence. The initial seven unit intervals give mass at least \(7\cdot14/(64\cdot16\cdot16)=49/8192\). The alternating-remainder estimate supports the displayed uniform lower bound. The delayed support controls earlier as well as later anchors.
> - **Q3 resolved.** The unsupported irrationality-exponent claim has been removed. An aperiodic Thue–Morse tail supplies irrationality once the target-selection issue in D9 is repaired.
>
> ## 5. Coverage and limitations
>
> ### Independent mathematical and strategic checks
>
> | Obligation | Assessment |
> |---|---|
> | Three Lean pointwise transfers | Correct signs, margins, fractional-part representatives and recurrence index offset. |
> | Two cofinal equivalences | Correct common witnesses and quantifier order. The middle-third argument supplies the required margins. |
> | Reduction to `V` | Correct conditional implication. Cofinal placement remains unproved. |
> | D1 | Both separating constructions establish incomparability with normality for general orbits. |
> | D2 | Block-constant spans prevent the earlier overlapping-denominator counterexample. At most two contributions share one dipole denominator at each affected index. |
> | D3 | Sparse unit weights give an irrational perturbation through unbounded zero runs and infinitely many nonzero digits. |
> | D4–D5 | Positivity and directional shadow estimates work conditional on the target. D9 prevents acceptance of the complete construction. |
> | D6 | Four-stratum isolation, progression selection, \(16^k\) factor and compression congruence are correct. D10 affects the final separation argument only. |
> | D7 | The finite-pole restriction, triple-logarithm divisor and unrestricted-visitation requirement are restored. |
> | D8 | Active-dipole bound, rational translation, vanishing-tail transfer and fixed-\(K\) difference comparison support both branches. |
> | Strategy | Model II alone justifies suspending searches relying solely on its shared invariants. No proof of actual BBP placement follows. |
>
> In particular, Branch 1's upper bound is consistent with
>
> \[
> \frac{11}{21}+\frac1{15}=\frac{62}{105}<\frac34.
> \]
>
> Branch 2's rational translation is directly supported by the supplied `AffineOrbit` theorem. The Beta-integral lower bound dominates the overlapping perturbations for each fixed \(K\) after increasing the support threshold.
>
> ### Scope and guides
>
> Examined the supplied eight-file index patch on `feature/attempt-11`, baseline `390028096217bf402e9f297d81bef661b782f8d3`, identified by the caller as 74,546 bytes with SHA-256
>
> `b8d409ed939b58b1533493d73f63d62929ba0e42b7cceca70357398b1b2b9863`.
>
> Read and applied all four supplied guides in full at baseline `3900280`.
>
> - `AGENTS.md`
> - `docs/gemini-review.md`
> - `docs/code-reviews/lean-adversarial-review-prompt.md`
> - `docs/code-reviews/lean-proof-strategy-and-tooling-review.md`
>
> Compared all 15 original items against the revised patch and recorded dispositions, including the supplied inherited evidence.
>
> ### Verification limits
>
> This was an independent, read-only mathematical and textual recheck. I did not invoke tools, inspect the checkout, recompute hashes, run Lean or Python, access meters, contact services, modify files or mutate Git.
>
> The successful Lean test, earlier unchanged-module build, guarded axiom checks, documentation validation, 39 unit tests, whitespace checks and frozen checker executions remain caller receipts. The actual checker scripts were outside this recheck packet.
>
> **Acceptance disposition:** The Lean component and Model II are supported. Combined Cycle 1 acceptance remains blocked by D9–D11 pending correction and focused verification. No unconditional π visitation result has been established.

**Caller dispositions after first focused recheck (`D9–D11`):**

- **D9 — Implemented:** Decoupled Model I's interpolation threshold `N_0 = 2^(s_1)` from its digit-restriction threshold by choosing `M_1 > N_0`, integer `m` with `[m / 16^(M_1), (m + 1/2) / 16^(M_1)] subset (pi, pi + tau)`, `s_2 > s_1` with `2^(s_2) > M_1 + 2`, setting digit `d_(M_1) = 1`, and prescribing canonical avoiding (`(1, 2)` Thue-Morse) or disjunctive (`1` on `union_(s>=s_2) [2^s, 2^s + s^2]` + all words in gaps) digits for `n >= M_1 + 1`, refuting cofinal `J_s` placement for all `s >= s_2` while keeping `c_n* > 0` for all `n >= 0` and strict `(DS)` for all `s >= 32` (`docs/m4-fourier-windows.md` §2, `docs/research-log.md`).
- **D10 — Implemented:** Replaced the fixed-lattice phrasing at the end of `docs/m4-fourier-windows.md` §3 with `q_s = den(W_(2^s)^R) <= D_0` and `d = den(T(0))`, giving `T(2^s + 1) in (1 / (d * q_s)) * Z` and `|T(2^s + 1)| >= 1 / (d * q_s) >= 1 / (d * D_0)` for all large `s` when `T != 0`.
- **D11 — Implemented:** Replaced the abridged summary in `docs/agy-reports/m4-continuation-review.md` with verbatim full responses for both `01a2aad8-2af1-7b31-ab9a-096d6a862dc2` and `01a2aae0-5adf-74c1-9785-eff2271bf74c`, keeping caller dispositions explicitly separate.

**Second focused recheck completed (`D9–D11`).** Revised 8-file index patch
`/tmp/pi-m4-cycle1-recheck2-20261225/diff.patch` (SHA-256
`9dc1dc25496eb03574935b952007f1f7df17d7c4a2b3760ae41ee54868d2a2c8`,
102,083 bytes; session `01a2aae4-5719-7983-a45b-80ef7cbde84b`, duration 40s).
Verbatim full response follows (`/tmp/pi-m4-cycle1-recheck2-20261225/recheck2_response.md`).

> ## 1. Verdict
>
> **D9 and D10 resolved. D11 substantially repaired, with exact preservation unverified.** Combined Cycle 1 acceptance remains pending the evidence identified in Q4.
>
> The revised Model I construction establishes the required compatibility between approximation and digit restrictions. The Wall-C variable-denominator separation argument is valid. No new mathematical defect was found in these repairs.
>
> `V`, `Hπ`, M4 and `PiHexadecimalDisjunctivity` remain open.
>
> | Item | Recheck result |
> |---|---|
> | D9 | Resolved |
> | D10 | Resolved |
> | D11 | Structural correction verified. Byte-for-byte preservation pending Q4. |
>
> ## 2. Defects
>
> **None remaining or newly established.**
>
> ### D9 — Resolved
>
> **Location:** `docs/m4-fourier-windows.md`, §2, Model I, Target selection and Verified conjunction.
>
> The revised quantifier order works. Fix \(N_0\) and \(\tau>0\), then choose \(M_1>N_0\) sufficiently large that a half-cylinder lies strictly inside \((\pi,\pi+\tau)\).
>
> The fixed digit and arbitrary subsequent digits contribute between
>
> \[
> 16^{-M_1-1}
> \quad\text{and}\quad
> 2\cdot16^{-M_1-1},
> \]
>
> which fits strictly inside the selected half-cylinder. Both prescribed tails therefore satisfy the approximation requirement independently of π's unknown subsequent digits.
>
> Choosing \(2^{s_2}>M_1+2\) separates the dyadic block prescriptions from the fixed prefix. Since \(j\le s^2\) for permitted shifts, every selected digit lies inside the prescribed block. The complementary gaps grow without bound, permitting the disjunctive construction.
>
> The earlier positivity and strict shadow estimates remain applicable. Eventual avoidance for every \(s\ge s_2\) suffices to refute cofinal placement. The corresponding research-log and caller-disposition updates agree with this construction.
>
> ### D10 — Resolved
>
> **Location:** `docs/m4-fourier-windows.md`, §3, final proof paragraph.
>
> Writing \(d=\operatorname{den}(T(0))\) and \(q_s=\operatorname{den}(W_{2^s}^R)\), the telescoping identity gives
>
> \[
> dq_sT(2^s+1)\in\mathbb Z.
> \]
>
> Consequently, whenever \(T(2^s+1)\ne0\) along the bounded-denominator subsequence,
>
> \[
> |T(2^s+1)|\ge\frac1{dq_s}\ge\frac1{dD_0}.
> \]
>
> Eventual nonvanishing of a nonzero rational function contradicts convergence to zero. The argument requires no divisibility relation between \(q_s\) and \(D_0\).
>
> ### D11 — Structural correction verified
>
> **Location:** `docs/agy-reports/m4-continuation-review.md`, Research cycle 1.
>
> Both recorded responses now contain substantive findings, supporting arguments, original recommendations, coverage and verification limits. Caller dispositions are separately identified. The previous attribution problems in D5 and Q2 are corrected in the displayed text.
>
> Exact preservation remains subject to Q4.
>
> ## 3. Nonblocking improvements
>
> **None.**
>
> ## 4. Open questions or missing evidence
>
> ### Q4 — Exact preservation of both original responses
>
> **Location:** `docs/agy-reports/m4-continuation-review.md`, Research cycle 1, initial review and first focused recheck blockquotes.
>
> The supplied packet contains both responses within the revised patch. I could not identify separately supplied original response bodies against which to compare those blockquotes independently.
>
> The displayed records support substantive completeness, but cannot establish byte-for-byte identity with their own source captures.
>
> **Smallest check:** The caller should compare each original response file against its extracted Markdown blockquote after reversing only the blockquote prefixes. Report both comparison results, preserving whitespace, Unicode and terminal newlines. Alternatively, supply the two independently captured originals for comparison.
>
> This question blocks certification of D11's explicitly requested byte-for-byte preservation. It does not undermine D9 or D10.
>
> ## 5. Coverage and limitations
>
> Reviewed the supplied eight-file index patch on `feature/attempt-11`, baseline `390028096217bf402e9f297d81bef661b782f8d3`, identified by the caller as 102,083 bytes with SHA-256
>
> `9dc1dc25496eb03574935b952007f1f7df17d7c4a2b3760ae41ee54868d2a2c8`.
>
> Read and applied all four supplied guides in full at baseline `3900280`.
>
> - `AGENTS.md`
> - `docs/gemini-review.md`
> - `docs/code-reviews/lean-adversarial-review-prompt.md`
> - `docs/code-reviews/lean-proof-strategy-and-tooling-review.md`
>
> **Independent checks:** Mathematical reconstruction of D9 and D10, inspection of the revised review record, and consistency checks against the associated research and strategy records.
>
> **Caller receipts:** Successful documentation validation, 39/39 unit tests, both whitespace checks, and previous successful Lean build and test results for the unchanged Lean files.
>
> I did not invoke tools, recompute hashes, inspect the checkout, execute builds or tests, access meters, contact services, modify files or mutate Git.
>
> **Acceptance disposition:** The focused mathematical repairs are supported. The sole outstanding acceptance issue is Q4, concerning independent evidence of exact review-response retention.

**Caller disposition after second focused recheck (`Q4`):**

- **Q4 — Implemented:** Executed exact byte-for-byte extraction and unquoting (`l[2:]` for `"> "` lines, `""` for `">"` blank lines, joined with `"\n"`, accounting for Codex `-o` omitting a trailing newline byte on all three raw capture files) from `docs/agy-reports/m4-continuation-review.md` against the three original raw files:
  1. Initial review `/tmp/pi-m4-cycle1-review-20261225/review_response.md` (`01a2aad8-2af1-7b31-ab9a-096d6a862dc2`): `18,922` bytes, `ends_with_nl=False`, `has_cr=False`, extracted == raw `True`, SHA-256 `6129794f22ff7752cc9fc0fc77870a1f02be73ddfde8db4c04dddd4413fd11b1`.
  2. First focused recheck `/tmp/pi-m4-cycle1-recheck-20261225/recheck_response.md` (`01a2aae0-5adf-74c1-9785-eff2271bf74c`): `10,775` bytes, `ends_with_nl=False`, `has_cr=False`, extracted == raw `True`, SHA-256 `b0372c743fb67d258619b5eb2599d7bb110d4e50db53c4ac2d69134d70f3580f`.
  3. Second focused recheck `/tmp/pi-m4-cycle1-recheck2-20261225/recheck2_response.md` (`01a2aae4-5719-7983-a45b-80ef7cbde84b`): `5,058` bytes, `ends_with_nl=False`, `has_cr=False`, extracted == raw `True`, SHA-256 `e4109e9b62268544c0d803f69cb3b80d7ab961625e82d992b1c50bf5999e9483`.

**Cycle summary.** Three complete responses (`01a2aad8`, `01a2aae0`, `01a2aae4`).
Eleven defects (`D1–D11`) fixed and rechecked (`0` remaining defects), four
nonblocking improvements (`I1–I4`) implemented and rechecked, four open
questions (`Q1–Q4`) resolved (`0` acceptance-blocking questions remaining).
`V`, `Hπ`, M4 and `PiHexadecimalDisjunctivity` remain open.

## Research cycle 2 — 2026-12-25

### Initial independent Astra acceptance review (`01a2ab02-987e-7173-a7b7-03c91ccecf12`)

- **Reviewer model & session:** `gpt-6.3-astra` via `codex exec` in a fresh, uninvolved read-only context (`session id: 01a2ab02-987e-7173-a7b7-03c91ccecf12`; `--disable code_mode_host --web-search disabled --ephemeral -s read-only`; `70,932` tokens, `2m31s`, exit `0`; OpenAI allowance meter `35% → 35%`, credit balance `31793.4978140000` unchanged).
- **Reviewed scope & baseline:** 8-file staged index diff against `512d71dd9478ce0baa5e37c602c59c3ea7e3befa` (`PiDisjunctivity.lean`, `PiDisjunctivity/OneSidedBBPDisjunctivity.lean`, `Test.lean`, `docs/m4-handoff.md`, `docs/m4-one-sided-disjunctivity.md`, `docs/proof-blueprint.md`, `docs/proof-plan.md`, `docs/research-log.md`; `81,792` bytes, SHA-256 `30fcaa15468a54a48a9dabed1ee87104567f63f3c29b50d4b5b8f19bf50b1d89`; packet `/tmp/pi-m4-cycle2-review-20261225/full_packet.md`, SHA-256 `d02712db763df47700a51811bf50400b7fca84d2b07abfcef0df0fe2e7c639ec`).
- **Guides supplied in full at `512d71d`:**
  - `AGENTS.md` (`196eaccb19baf890bd66b9c6ba9a440d7d61f58fbae9ea111b4f9066829fef77`)
  - `docs/gemini-review.md` (`aa856abbedc38d74427347cc2a78702632ddb287e3bd7a725c8b7919b4894b22`)
  - `docs/code-reviews/lean-adversarial-review-prompt.md` (`5e1ed89a9548069129a6ca36272679c7f608b255767dc656e92363937c89e289`)
  - `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` (`01bfcae91c73174f7a6b7c88aac7df8174e4283db5b7d8ae580fcd6963b7c251`)
- **Verbatim response capture (`/tmp/pi-m4-cycle2-review-20261225/review_response.md`, raw `11428` bytes, `ends_with_nl=False`, `has_cr=False`, raw SHA-256 `caf88a92fd38419fdb083b5b67016c743ae5ebb6d890484495c6fceb390a3b1b`; `13` trailing-double-space hard-break lines trimmed solely to satisfy `git diff --cached --check`, giving `11402` unquoted bytes with SHA-256 `9c9fe2092a9b54787499b3ed86dc8e59e5b66d824b550512bb72f700fe7405d4`):**

> ## 1. Verdict
>
> **Changes requested.** The supplied Lean proofs support the unconditional positive, irrational, disjunctive, non-normal dipole construction and the conditional π transfer theorem. I found no mathematical defect in those theorem statements or their visible proof chains.
>
> The transfer analysis contains a false universal identity, an incorrect cylinder endpoint, and unsupported implications concerning π and the proposed research priorities. These block acceptance of the eight-file patch as submitted. `V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain open.
>
> | Obligation | Assessment |
> |---|---|
> | Quarter-interior placement at admissible anchors | Supported by the supplied discrepancy theorem |
> | Signed perturbation and π transfer | Valid conditional reduction |
> | Dipole positivity, convergence, disjunctivity, irrationality and non-normality | Supported by the supplied proofs |
> | Intermediate-block control at the same qualifying shift | Open |
> | Universal Gate-1 fractional-part identity | Refuted by D1 |
> | Necessity of the proposed Cycle 3 invariant | Unsupported by D5 |
>
> ## 2. Defects
>
> **D1 — High. The universal Gate-1 carry identity is false.**
> `docs/m4-one-sided-disjunctivity.md:70–74`, `docs/research-log.md:9550`.
>
> Write \(a=\operatorname{fract}(16^tS_N)\) and \(u=S_{N+t}\) for the null model. Since \(0<u<1\),
>
> \[
> a+\operatorname{fract}(B_{N,t})=
> \begin{cases}
> u & a\le u,\\
> 1+u & a>u.
> \end{cases}
> \]
>
> The documented identity asserts the second branch for every shift.
>
> A concrete counterexample follows from the supplied `null_4C` formula. Take \(N=1,t=14\). Direct rational arithmetic gives
>
> \[
> S_1=\frac{1072}{45045},\qquad
> \operatorname{fract}(16^{14}S_1)=\frac{67}{45045}.
> \]
>
> Indeed \(16^{15}\equiv1\pmod{45045}\) and \(1072=16\cdot67\). Meanwhile, positivity of \(S_{16}\) gives
>
> \[
> S_{15}>-\frac{4C(16)}{16}>
> \frac1{512}>\frac{67}{45045},
> \]
>
> where \(-4C(16)>10/132-4/129-1/270>1/32\).
>
> Thus the sum of fractional parts equals \(S_{15}\), contradicting the asserted universal formula.
>
> **Repair:** State the piecewise identity or restrict the carry-one conclusion to frozen hits in \((3/4,7/8)\). The intended cancellation of those visits survives unchanged. Add the counterexample as an exact checker regression. High confidence in the finding and algebraic repair. The regression is unrun.
>
> **D2 — High. The checker tests the wrong digit-12 quarter-interior.**
> `docs/m4-one-sided-disjunctivity.md:72–74,89`, `docs/research-log.md:9550`, supplied `checker.py`, frozen-hit loop.
>
> The correct interval is
>
> \[
> [(12+1/4)/16,(12+3/4)/16)=[49/64,51/64).
> \]
>
> The checker uses \([49/64,55/64)\), which also contains the entire digit-13 quarter-interior and the intervening gap. The seven reported hits therefore do not establish seven digit-12 quarter-interior hits.
>
> **Repair:** Use `Fraction(51, 64)` as the upper endpoint, rerun the count, revise the threshold and receipts accordingly, and update every associated numerical claim. Retain the wider interval separately if useful. The corrected count is unknown from the supplied evidence.
>
> **D3 — High. The π avoidance equivalence does not follow from the BBP split.**
> `docs/m4-one-sided-disjunctivity.md:76–78`, `docs/research-log.md:9551`.
>
> Failure of the small-block condition at qualifying frozen hits does not imply that π avoids the cylinder. A larger perturbation can preserve membership, and π can visit at shifts where the frozen prefix misses the quarter-interior.
>
> For example, a frozen point at the cylinder midpoint and a positive block displacement of \(3/(16\cdot16^w)\), with zero tail, violates the proposed \(1/(8\cdot16^w)\) bound while retaining the word. This separates the claimed implication at the level of the stated inequalities.
>
> **Repair:** Delete the biconditional. State precisely that a common witness satisfying `hcell` and `hblock` is sufficient. Cylinder avoidance excludes such witnesses by contraposition. No converse has been established. Preserve both hypotheses in the handoff and research-log summaries.
>
> **D4 — Medium. Barrier A overstates what the period calculation establishes.**
> `docs/m4-one-sided-disjunctivity.md:56–64`, `docs/proof-plan.md:588`, `docs/m4-handoff.md`, Cycle 2 mathematical status.
>
> The \(N=36\) calculation demonstrates enormous periods at one anchor. It supplies no lower bound on the first qualifying hit at admissible cover anchors. In particular, \(r+(w+1)=2\) is incompatible with \(r>1\), so this example is outside the new cover theorem for every \(w\).
>
> Moreover, the reported \(P_{36}/T_0=1\) means stepping by \(T_0\) fixes the entire rational phase at this example. It cannot demonstrate nontrivial pure 17-adic grid translations there. A large full period alone does not force target hits to occur late.
>
> **Repair:** Label this a finite scale diagnostic at a non-cover anchor. Replace the assertion about generic hit locations with the supported observation that the complete-period guarantee supplies no sufficiently short hitting-time bound. Distinguish any separately established asymptotic order bounds from this calculation.
>
> **D5 — Medium. The proposed strategy restriction is stronger than the countermodel evidence.**
> `docs/m4-one-sided-disjunctivity.md:68,78`, `docs/proof-plan.md:588`, `docs/research-log.md:9552–9554`.
>
> The examples eliminate arguments relying solely on properties shared with the relevant avoiding models. They do not establish that every viable mechanism must explicitly combine global rational forcing and irrationality. Other distinguishing arithmetic information remains logically possible. The dipole itself also demonstrates that global rational-function forcing is unnecessary for disjunctivity in the broader series class.
>
> **Repair:** Retain the proposed coupling as a justified Cycle 3 candidate. Reopen the suspended route upon any independently demonstrated invariant that excludes the relevant countermodels and controls the required joint witnesses. Remove the mathematical necessity claim.
>
> **D6 — Medium. The blueprint prematurely records acceptance.**
> `docs/proof-blueprint.md:107`, `docs/research-log.md:9555`.
>
> The blueprint says “Kernel checked and independently reviewed” while the cycle receipt records pending review. This review identifies outstanding defects.
>
> **Repair:** Record caller-validated, independent acceptance pending until substantive corrections and focused recheck are complete.
>
> ## 3. Nonblocking improvements
>
> **I1 — Complete the advertised theorem-type audits.**
> `Test.lean:4507–4560`.
>
> The explicit type examples cover ten public results through six individual applications and one four-result conjunction. `dipole17Block_pos` and `summable_dipole17Block` receive axiom guards but lack corresponding explicit type examples.
>
> Add those two applications or narrow the “12 declarations” type-audit comment. Low cost and useful protection against interface drift.
>
> **I2 — Make the transfer test discriminate between the actual and null coefficients.**
> Supplied `checker.py`, `main()` transfer loop, and `docs/research-log.md:9547–9550`.
>
> The loop evaluates block cancellation only for `4C`. The actual \(A\) calculation stops at denominator and order diagnostics. For the corrected cell, separately report frozen-hit counts, simultaneous small-block counts, and combined-phase hits for both models over the same finite window. Record explicitly whether the stated separation criterion passed, failed, or remained inconclusive. This is a small, unrun extension.
>
> **I3 — Correct checker provenance and stale descriptions.**
> Supplied `checker.py` opening docstring and transfer-loop comment, `docs/m4-one-sided-disjunctivity.md:82–91`.
>
> The docstring advertises different stage indices and a zero-digit desert check absent from the executable assertions. The comment says shifts through 80 while the loop reaches 119. Align these descriptions with execution. Preserve the script or its exact source in durable review evidence because a `/tmp` path and digest alone cannot reproduce it after deletion.
>
> **I4 — Correct the baseline declaration reference.**
> `docs/research-log.md:9545`.
>
> The supplied `DenominatorGrid.lean:127–135` names the theorem `bbpCover_prefix_words`. Replace `bbpCover_prefix_all_words_in_period` with that declaration. This makes the claimed baseline improvement directly traceable.
>
> ## 4. Open questions or missing evidence
>
> **Q1 — Transitive import independence.**
> `PiDisjunctivity/OneSidedBBPDisjunctivity.lean:8–15`, `docs/m4-one-sided-disjunctivity.md:48`.
>
> The visible imports and proof applications support the absence of direct Weyl-differencing use. The transitive import graph was not supplied, and axiom guards cannot establish its contents.
>
> **Smallest caller check:** Supply the recursive module dependency closure for the standalone module, identifying any `WeylDifferencing` or exponential-sum modules. This is required for the stronger advertised import-graph claim. Alternatively, narrow that claim to the demonstrated proof dependencies.
>
> **Q2 — Exact checker-to-Lean coefficient correspondence.**
> Supplied `checker.py`, `null_4C`, and `PiDisjunctivity/BBP/WallCAvoidingModels.lean`.
>
> The surrounding excerpts establish universal prefix bounds but omit the defining equation of `nullBBPFourRat`.
>
> **Smallest caller check:** Supply that definition and the inclusive prefix definition. This confirms the exact counterexample in D1 and numerical receipts against the project constants. The carry distinction itself follows directly from fractional-part arithmetic.
>
> **Q3 — Exact normality predicate.**
> `PiDisjunctivity/OneSidedBBPDisjunctivity.lean`, `not_isNormalInBase_dipole17BBPConst`.
>
> The proof visibly contradicts convergence of the \([0,1/2)\) prefix frequency to \(1/2\). The supplied `Stoneham/Normality.lean:830–910` excerpt omits the predicate definition.
>
> **Smallest caller check:** Supply `Stoneham.IsNormalInBase` and its immediately referenced frequency definition to complete independent statement verification.
>
> ## 5. Coverage and limitations
>
> Reviewed the supplied eight-file patch against baseline `512d71dd9478ce0baa5e37c602c59c3ea7e3befa`, identified by the caller’s SHA-256 `30fcaa15468a54a48a9dabed1ee87104567f63f3c29b50d4b5b8f19bf50b1d89`.
>
> Read and applied all four guides supplied in full at that baseline.
>
> - `AGENTS.md`
> - `docs/gemini-review.md`
> - `docs/code-reviews/lean-adversarial-review-prompt.md`
> - `docs/code-reviews/lean-proof-strategy-and-tooling-review.md`
>
> Independently inspected the written propositions, proof dependencies, word quantifiers, inclusive-prefix indexing, signed perturbation margins, rational-denominator irrationality argument, stage collapse, geometric tail estimates, desert counting, checker logic, and strategy implications. The dipole proof preserves one common start for every digit, including leading zeros. The π theorem correctly retains the frozen-hit hypothesis and uses the tail at \(N+t\).
>
> All build, test, axiom, documentation, Git, and checker execution outcomes are caller receipts. I invoked no tools, performed no independent compilation or execution, and did not recompute hashes. Proposed checks and repairs remain unrun.
>
> **Acceptance remains blocked pending D1–D6 disposition, resolution of material evidence questions, and focused independent recheck of substantive corrections.**

**Caller dispositions after initial review (`D1–D6`, `I1–I4`, `Q1–Q3`):**

- **D1 — Fixed:** Replaced the false universal carry-`1` assertion in [m4-one-sided-disjunctivity.md](../m4-one-sided-disjunctivity.md) §3.2 and [research-log.md](../research-log.md) with the exact piecewise Gate-1 carry identity ($a + \operatorname{fract}(B_{N,t}^{(4C)}) = u$ when $a \le u$, and $1 + u$ when $a > u$, for $a = \operatorname{fract}(16^t S_N^{(4C)})$ and $u = S_{N+t}^{(4C)} \in (0, 1)$), added the exact carry-`0` regression $(N = 1, t = 14)$ ($S_1^{(4C)} = 1072/45045$, $a = 67/45045 < S_{15}^{(4C)} < 1/40$) to `checker_v2.py`, and restricted the carry-`1` anti-phase-locking conclusion to target cells above $1/40$ (such as $[49/64, 51/64)$ and $[3/4, 7/8)$ when $N + t \ge 1$).
- **D2 — Fixed:** Updated `checker_v2.py` (`7dabb282b6503a89042453bce2c13e8befca34b41c48fa565a0bec515e2bea19`), [m4-one-sided-disjunctivity.md](../m4-one-sided-disjunctivity.md) §§3.2–3.3, and [research-log.md](../research-log.md) to evaluate the exact digit-`12` quarter-interior $[49/64, 51/64)$ separately from the wider $(3/4, 7/8)$ sub-interval $[49/64, 55/64)$.
- **D3 — Fixed:** Removed the unsupported biconditional in [m4-one-sided-disjunctivity.md](../m4-one-sided-disjunctivity.md) §§2.1 & 3.3, [m4-handoff.md](../m4-handoff.md), and [research-log.md](../research-log.md); stated accurately that a joint `(hcell, hblock)` witness is sufficient for word occurrence in $\pi$ (so cylinder avoidance excludes joint witnesses by contraposition, while neither `hcell` nor `hblock` is necessary).
- **D4 — Fixed:** Reframed Barrier A in [m4-one-sided-disjunctivity.md](../m4-one-sided-disjunctivity.md) §3.1, [proof-plan.md](../proof-plan.md), and [m4-handoff.md](../m4-handoff.md) accurately: `bbpCover_prefix_quarter_interior_in_period` supplies no short hitting-time bound ($t = O(1)$ or $t \ll N$), while $N = 36$ is labeled explicitly as a non-cover first-$17^2$ finite scale diagnostic ($r + (w + 1) = 2$ violates `hr : 1 < r`, and $P_{36}/T_0 = 1$ means $17 \mid T_0$, fixing the rational phase under $T_0$-steps).
- **D5 — Fixed:** Removed the mathematical necessity claim in [m4-one-sided-disjunctivity.md](../m4-one-sided-disjunctivity.md) §3.3, [proof-plan.md](../proof-plan.md), [m4-handoff.md](../m4-handoff.md), and [research-log.md](../research-log.md); retained global $c_n \in \mathbb{Q}(n)$ + irrational period sum as a concrete Cycle 3 candidate while keeping reopening open to any independently demonstrated invariant excluding the relevant countermodels.
- **D6 — Fixed:** Updated the new row in [proof-blueprint.md](../proof-blueprint.md) to `**Kernel checked**` with a direct link to this review record rather than prematurely asserting completed review acceptance before the focused recheck.
- **I1 — Implemented:** Added explicit full-type `example` checks for `dipole17Block_pos` and `summable_dipole17Block` in `Test.lean` (`OneSidedBBPDisjunctivityAudit`), matching all `12` public theorems and `12` `#print axioms` guards.
- **I2 — Implemented:** Extended `checker_v2.py` to evaluate `A(n)` and `4 C(n)` side by side across $1 \le t < 240$ at $N = 36$ on $[49/64, 51/64)$ (`A=(6, 0, 0, 14, 23)` vs. `4C=(3, 0, 0, 0, 14)`), exposing and recording the negative generic-shift transfer result (`0/6` small-block `< 1/128` hits on `A(n)` despite `14` total `[12/16, 13/16)` cylinder hits via non-small displacements).
- **I3 — Implemented:** Aligned `checker_v2.py` stage indices ($k = 0, 1, 2$, $w = 0, 1, 2$, $273$ cells) with `OneSidedBBPDisjunctivity.lean`, added an explicit stage-`0` $16\times$ desert assertion on $[69, 1104)$, aligned all docstring/comment ranges, and embedded `checker_v2.py` verbatim in [m4-one-sided-disjunctivity.md](../m4-one-sided-disjunctivity.md) §4 for durable reproducibility.
- **I4 — Implemented:** Corrected `bbpCover_prefix_all_words_in_period` to `bbpCover_prefix_words` (`DenominatorGrid.lean:127`) in [research-log.md](../research-log.md).
- **Q1 — Answered & supplied:** Executed recursive import traversal from `PiDisjunctivity.OneSidedBBPDisjunctivity`; its complete 18-module `PiDisjunctivity.*` closure is `BBP.Series`, `BBP.Orbit`, `BBP.RationalPrefix`, `BBP.PrimeDenominator`, `BBP.EulerCover`, `PrimeGrid17`, `Definitions`, `RationalHexOrbit`, `ShiftedGrid`, `RationalGridDiscrepancy`, `BlockValue`, `Digits`, `Cylinders`, `FiniteWordDiscrepancy`, `BBP.DenominatorGrid`, `BBP.Tail`, `Stoneham.Normality`, and `OneSidedBBPDisjunctivity` (zero `WeylDifferencing` or exponential-sum modules; recorded in [m4-one-sided-disjunctivity.md](../m4-one-sided-disjunctivity.md) §2.2 and supplied in the focused recheck packet).
- **Q2 — Answered & supplied:** Included `PiDisjunctivity/BBP/WallCAvoidingModels.lean:35..58` (`nullBBPFourRat` and `nullBBPFourPartialSumRat`) verbatim in the focused recheck packet, confirming exact correspondence with `null_4C` and `prefix_table` in `checker_v2.py`.
- **Q3 — Answered & supplied:** Included `PiDisjunctivity/Stoneham/Normality.lean:148..168` (`IsEquidistributedModOne` and `IsNormalInBase`) verbatim in the focused recheck packet and cited the predicate in [m4-one-sided-disjunctivity.md](../m4-one-sided-disjunctivity.md) §2.2.

### First focused independent Astra recheck (`01a2ab0d-d446-7201-ab17-417ee262112f`)

- **Reviewer model & session:** `gpt-6.3-astra` via `codex exec` in a fresh read-only context (`session id: 01a2ab0d-d446-7201-ab17-417ee262112f`; `--disable code_mode_host --web-search disabled --ephemeral -s read-only`; `74,273` tokens, `2m24s`, exit `0`; OpenAI allowance meter `35% → 35%`, credit balance `31793.4978140000` unchanged).
- **Reviewed scope & baseline:** 9-file staged index diff against `512d71dd9478ce0baa5e37c602c59c3ea7e3befa` (`115,622` bytes, SHA-256 `502908ac467ff6dc64210fcdffa91b31ae5effdb2ce304c1c26fbc6cff00da53`; packet `/tmp/pi-m4-cycle2-recheck-20261225/recheck_packet.md`, SHA-256 `49887546db6d9015743edaf2878564d9aa3d683f01e4c296d9546a921444755c`).
- **Verbatim response capture (`/tmp/pi-m4-cycle2-recheck-20261225/recheck_response.md`, `8955` bytes, `ends_with_nl=False`, `has_cr=False`, byte-identical unquoted SHA-256 `78e1c0fe26f72ba88aeb2624d5a137c34e049c7f577c5a848b20225b4de9affd`):**

> ## 1. Verdict
>
> **Changes requested.** The Lean results support the unconditional positive, irrational, disjunctive, non-normal dipole construction and the conditional π transfer theorem. I found no new Lean proof or trust defect.
>
> The revised transfer analysis still contains an incorrect inequality and draws conclusions beyond the checker’s evidence. These issues block acceptance of the nine-file patch. `V`, `Hπ`, M4, and `PiHexadecimalDisjunctivity` remain open.
>
> ## 2. Recheck status and defects
>
> ### Previous findings
>
> | ID | Status | Assessment |
> |---|---|---|
> | D1 | **Partially resolved** | The piecewise carry identity and exact carry-zero regression are correct. One overgeneralized inequality remains. |
> | D2 | Resolved | The checker and documentation distinguish `[49/64,51/64)` from `[49/64,55/64)` correctly. |
> | D3 | Resolved | The common-witness sufficiency statement and avoidance contrapositive are correct. |
> | D4 | **Partially resolved** | The non-cover diagnostic and period interpretation are corrected. The asserted smallest admissible anchor requires additional evidence under Q4. |
> | D5 | Resolved | Global rational forcing coupled with irrationality is now a candidate. Other distinguishing invariants remain eligible. |
> | D6 | Resolved | The blueprint records kernel checking without claiming completed independent acceptance. |
> | I1 | Implemented | All 12 public theorem types are exercised, including both previously omitted applications. All 12 axiom guards are present. |
> | I2 | **Partially implemented** | Both models receive comparable measurements. The subsequent interpretation exceeds the measured statistics under D7. |
> | I3 | **Partially implemented** | Stage indices, desert verification, loop bounds and durable source are corrected. One checker-description mismatch remains under D9. |
> | I4 | Implemented | `bbpCover_prefix_words` matches `DenominatorGrid.lean:127`. |
> | Q1 | Resolved | The supplied 18-module project closure excludes the named Weyl-differencing and exponential-sum modules. |
> | Q2 | Resolved | The seven coefficient terms and inclusive prefix recurrence match `WallCAvoidingModels.lean:41–49`. |
> | Q3 | Resolved | `Normality.lean:151–161` confirms precisely the frequency predicate contradicted by the desert proof. |
>
> ### Remaining defect
>
> **D1 — Medium. The revised carry-one argument contains a false inequality.**
>
> `docs/m4-one-sided-disjunctivity.md`, §3.2, Gate 1, carry-one bullet.
>
> The text assumes \(a\ge 1/40\) and concludes
>
> \[
> u<1/40<49/64\le a.
> \]
>
> The last inequality does not follow. Using the supplied exact prefix, take \(N=1,t=1\). Then
>
> \[
> a=\frac{17152}{45045}\in(1/40,49/64).
> \]
>
> The carry-one conclusion nevertheless holds because \(u<1/40\le a\).
>
> **Repair.** Use \(u<1/40\le a\) for the general branch. State \(49/64\le a\) separately for the two designated checker intervals. The piecewise identity, equality case, and \((1,14)\) regression remain valid.
>
> ### New defects
>
> **D7 — High. The checker does not establish that all 14 actual-prefix cylinder hits occur through non-small displacements.**
>
> `docs/m4-one-sided-disjunctivity.md`, opening impact statement, §3.3 and §4 checker loop. Also `docs/m4-handoff.md`, `docs/proof-plan.md:588`, `docs/research-log.md:9550`, and the I2 disposition in `docs/agy-reports/m4-continuation-review.md`.
>
> The checker increments `total_cyl12` independently, but evaluates `dist_int(B_Nt) < block_tol` only inside the frozen quarter-interior branch.
>
> The reported \(A=(6,0,0,14,23)\) establishes that all 14 combined-cylinder hits occur outside the frozen quarter-interior. It does not determine their block distances.
>
> For example,
>
> \[
> a=\frac{97}{128},\qquad B=\frac1{256}
> \]
>
> gives a frozen point outside the quarter-interior, a combined point inside the digit-12 cylinder, and \(\operatorname{dist}(B,\mathbb Z)<1/128\). This separates the two assertions mathematically.
>
> **Repair.** Count small-block displacements independently among all combined-cylinder hits. Report that count for both models and revise the affected statements accordingly. Alternatively, remove the unmeasured displacement characterization and retain the established frozen-cell distinction.
>
> The proposed additional measurement is unrun. The actual count remains unknown.
>
> **D8 — Medium. The finite diagnostic is generalized into an unsupported claim about transfer outside shadow windows.**
>
> `docs/m4-one-sided-disjunctivity.md`, §3 introduction, §3.3 and closing scope paragraph. Also `docs/research-log.md:9550–9554`, `docs/proof-plan.md:588`, and the Cycle 2 handoff.
>
> The experiment establishes failure of the simultaneous criterion at six qualifying shifts for one word, one anchor and one finite window. It supplies no general failure theorem for other shifts, anchors, words or asymptotic regimes.
>
> Moreover, small blocks themselves readily occur. At \(N=36,t=1\),
>
> \[
> 0<B_{36,1}^{(A)}=A(37)
> <4\left(\frac1{297}-\frac1{302}\right)
> =\frac{20}{297\cdot302}<\frac1{128}.
> \]
>
> More generally, \(A(N+1)=O(N^{-2})\) follows directly from the displayed coefficients. The unresolved issue is simultaneous placement in the desired frozen cell.
>
> **Repair.** State that the diagnostic found zero joint witnesses in the tested window and failed to discriminate the models through that criterion. Retain suspension of the naive route as a research-priority decision. Remove language asserting general falsification outside shadow windows or a general absence of small-block guarantees.
>
> This leaves the conditional Lean theorem and the identified research obstruction intact.
>
> **D9 — Low. The embedded checker still advertises broader carry-one verification than it executes.**
>
> `docs/m4-one-sided-disjunctivity.md`, §4, checker docstring item 3 and transfer loop.
>
> The docstring claims an assertion at every frozen hit in \((3/4,7/8)\). The executable assertions cover `[49/64,55/64)` and its narrower subset. The omitted outer portions receive no such assertion.
>
> **Repair.** Restrict the docstring to the interval actually tested or add an independent assertion over the advertised interval. The universal mathematical carry argument remains available after D1 is repaired.
>
> ## 3. Nonblocking improvements
>
> **I5 — Make the numerical regression enforce its reported outcome.**
>
> `docs/m4-one-sided-disjunctivity.md`, §4, final `stats` assertions.
>
> The current assertions allow `PASS` even if the actual-model small-block count becomes positive or its combined-at-quarter-interior count changes. Those fields determine the reported transfer verdict.
>
> After resolving D7, assert the complete expected statistic tuples for this frozen deterministic fixture, including the additional measurement if retained. This is a low-cost protection against future checker drift. The proposed change is unrun.
>
> ## 4. Open questions or missing evidence
>
> **Q4 — Does \(r=2,w=0\) satisfy the cover congruence?**
>
> `docs/m4-one-sided-disjunctivity.md`, §3.1.
>
> The claim that \(614=(17^3-1)/8\) is the smallest cover anchor requires both `hr` and `hcong`. The supplied theorem requires
>
> \[
> 2\equiv1\pmod{\mathrm{bbpCoverLcm}(1)}.
> \]
>
> The definition or evaluation of `bbpCoverLcm 1` is absent from the supplied context.
>
> **Smallest resolution.** Supply its definition and evaluation, or replace the assertion with the established lower bound that every admissible anchor has \(N\ge614\). The exclusion of \(N=36\) already follows from `hr` alone.
>
> No other material evidence questions remain from Q1–Q3.
>
> ## 5. Coverage and limitations
>
> Reviewed the supplied nine-file staged patch against baseline `512d71dd9478ce0baa5e37c602c59c3ea7e3befa`, identified by caller SHA-256 `502908ac467ff6dc64210fcdffa91b31ae5effdb2ce304c1c26fbc6cff00da53`.
>
> Read and applied all four supplied guides in full.
>
> - `AGENTS.md`
> - `docs/gemini-review.md`
> - `docs/code-reviews/lean-adversarial-review-prompt.md`
> - `docs/code-reviews/lean-proof-strategy-and-tooling-review.md`
>
> Independently inspected the theorem hypotheses, common-witness quantifiers, signed margins, inclusive-prefix indexing, dipole cancellation, geometric tail bounds, normality contradiction, theorem-type applications, axiom guards, project import graph, checker predicates, numerical receipt interpretation and strategy dispositions.
>
> The initial review quotation preserves the substantive response, including all six defects, four improvements, three evidence questions and coverage limitations. The documented 26-byte reduction is consistent with trimming 13 double-space hard breaks. I did not independently verify byte equality or hashes.
>
> The build, Lean audit, documentation, unittest, Git and checker execution results are caller receipts. I invoked no tools, executed no checks, and made no changes.
>
> **Acceptance remains blocked by D1 and D7–D9, together with the unresolved anchor assertion in Q4.** The mathematical dipole result and conditional π transfer reduction remain supported.

**Caller dispositions after first focused recheck (`D1`, `D7–D9`, `I5`, `Q4`):**

- **D1 — Fixed:** Corrected the general carry-`1` inequality in [m4-one-sided-disjunctivity.md](../m4-one-sided-disjunctivity.md) §3.2 to $u = S_{N+t}^{(4C)} < \frac{1}{40} \le a$ whenever $a \ge \frac{1}{40}$ ($N + t \ge 1$), added the exact carry-`1`-below-$49/64$ regression $(N = 1, t = 1)$ ($a = 17152/45045 \in (1/40, 49/64)$, $a + \operatorname{fract}(B_{1,1}^{(4C)}) = 1 + S_2^{(4C)}$) to `checker_v3.py`, and stated $a > 3/4 > 1/40 > u$ separately for $[49/64, 51/64)$ and $(3/4, 7/8)$.
- **D7 — Fixed:** Added `small_block_at_cyl12` directly in `checker_v3.py` (`ecae1e74ec790330084571e0d855bec948032b0c3da6632d14acfdcbeed0c001`), measuring $\operatorname{dist}(B_{36,t}, \mathbb{Z}) < 1/128$ across all `14` `total_cyl12` shifts on `A(n)` (and `4 C(n)`), yielding `0/14` (`stats["A"] == (6, 0, 0, 14, 0, 23)`, `stats["4C"] == (3, 0, 0, 0, 0, 14)`), and updated [m4-one-sided-disjunctivity.md](../m4-one-sided-disjunctivity.md), [proof-plan.md](../proof-plan.md), [m4-handoff.md](../m4-handoff.md), and [research-log.md](../research-log.md) with that directly measured statistic.
- **D8 — Fixed:** Removed all generalizations beyond the tested finite window across [m4-one-sided-disjunctivity.md](../m4-one-sided-disjunctivity.md), [proof-blueprint.md](../proof-blueprint.md), [proof-plan.md](../proof-plan.md), [m4-handoff.md](../m4-handoff.md), and [research-log.md](../research-log.md); explicitly recorded and asserted in `checker_v3.py` that small blocks do occur at short shifts ($0 < B_{36,1}^{(A)} = A(37) < 1/128$, while $\operatorname{fract}(16 S_{36}^{(A)}) \notin [49/64, 51/64)$), framed the `0` joint `(hcell, hblock)` count strictly as a finite diagnostic failing to discriminate the models in that window, and retained suspension of unguided joint-witness searches strictly as a research-priority decision.
- **D9 — Fixed:** Added an explicit executable assertion over the entire open interval `Fraction(3, 4) < f_frozen < Fraction(7, 8)` on `4 C(n)` in `checker_v3.py` so the checker executes every carry-`1` check advertised in its docstring.
- **I5 — Implemented:** Added exact deterministic fixture assertions `assert stats["A"] == (6, 0, 0, 14, 0, 23)` and `assert stats["4C"] == (3, 0, 0, 0, 0, 14)` in `checker_v3.py` (embedded verbatim in [m4-one-sided-disjunctivity.md](../m4-one-sided-disjunctivity.md) §4).
- **Q4 — Resolved:** Replaced the unverified smallest-anchor equality claim in [m4-one-sided-disjunctivity.md](../m4-one-sided-disjunctivity.md) §3.1 with the established lower bound: `hr : 1 < r` alone forces $r + (w + 1) \ge 3$ and hence $N \ge (17^3 - 1)/8 = 614$ for every admissible cover anchor (already excluding $N = 36$ without requiring $2 \equiv 1 \pmod{\mathrm{bbpCoverLcm}(1)}$).

### Second focused independent Astra recheck (`01a2ab17-dcb0-78e1-9354-c3973a0084d6`)

- **Reviewer model & session:** `gpt-6.3-astra` via `codex exec` in a fresh read-only context (`session id: 01a2ab17-dcb0-78e1-9354-c3973a0084d6`; `--disable code_mode_host --web-search disabled --ephemeral -s read-only`; `66,637` tokens, `1m11s`, exit `0`; OpenAI allowance meter `35% → 35%`, credit balance `31793.4978140000` unchanged).
- **Reviewed scope & baseline:** 9-file staged index diff against `512d71dd9478ce0baa5e37c602c59c3ea7e3befa` (`130,511` bytes, SHA-256 `c81c45fafea33341100d0bc3c998e6d856e463343100a8185462b37d12b0a6d6`; packet `/tmp/pi-m4-cycle2-recheck2-20261225/recheck2_packet.md`, SHA-256 `22ec70cfff5bb6887577a9691ee19fe737519c705c86a6f5215016a1a72238ed`).
- **Verbatim response capture (`/tmp/pi-m4-cycle2-recheck2-20261225/recheck2_response.md`, `2901` bytes, `ends_with_nl=False`, `has_cr=False`, byte-identical unquoted SHA-256 `a970658a1201e5e2bbf3f385437c6cd3b70c6292bdc1e7bfe1e63f8f861657a0`):**

> ## 1. Verdict
>
> **Changes requested for one remaining documentation defect.** D1, D7, D9, I5 and Q4 are resolved. D8’s finite-window interpretation and research-priority decision are corrected, with one remaining evidence-attribution issue.
>
> The unconditional dipole construction and conditional π transfer theorem remain supported. `V`, `Hπ`, M4 and `PiHexadecimalDisjunctivity` remain open.
>
> ## 2. Defects
>
> **D8 — Low, partially resolved. The handoff still overstates the diagnostic’s evidentiary scope.**
>
> `docs/m4-handoff.md`, Cycle 2 mathematical-status bullet.
>
> The handoff attributes both the absence of a short hitting-time guarantee and confirmation of `F(n)` cancellation to the finite `checker_v3.py` diagnostic.
>
> The checker evaluates only `A(n)` and `4 C(n)` at the non-cover anchor \(N=36\). The hitting-time limitation follows from inspecting the complete-period theorem’s contract. The `F(n)` cancellation follows from the separate analytical argument in §3.2 of `m4-one-sided-disjunctivity.md`.
>
> **Repair.** Attribute these three conclusions separately in the handoff. Retain the checker’s exact numerical results unchanged. High confidence in the finding and proposed wording correction. No additional computation is needed for this distinction.
>
> ## 3. Nonblocking improvements
>
> None remaining.
>
> **I5 implemented.** Both complete six-component statistic tuples are now enforced by executable assertions.
>
> ## 4. Open questions or missing evidence
>
> None remaining.
>
> **Q4 resolved.** The lower bound \(r+(w+1)\ge3\) implies \(N\ge614\) without requiring evidence that equality is attainable under `hcong`.
>
> ## 5. Coverage and limitations
>
> Reviewed the supplied nine-file staged diff against baseline `512d71dd9478ce0baa5e37c602c59c3ea7e3befa`, identified by caller SHA-256 `c81c45fafea33341100d0bc3c998e6d856e463343100a8185462b37d12b0a6d6`.
>
> | Item | Recheck outcome |
> |---|---|
> | D1 | Correct general inequality, separate target-interval argument and both carry regressions |
> | D7 | Independent measurement across all combined-cylinder hits supports `0/14` |
> | D8 | Finite conclusions and priority decision corrected, residual handoff attribution above |
> | D9 | Executable assertion covers the entire advertised open interval |
> | I5 | Exact deterministic tuple assertions present |
> | Q4 | Valid lower-bound replacement |
>
> Read and applied all four supplied guides in full, including both adversarial review guides. Inspected the unchanged Lean contracts and audits, embedded checker logic, mathematical arguments, numerical receipt and updated status documents.
>
> Build, test, axiom-audit, Git and checker execution outcomes are caller receipts. I invoked no tools, executed no checks, recomputed no hashes and made no changes.
>
> **Acceptance remains pending the narrow D8 handoff correction.** No new Lean, mathematical-transfer or checker-computation defect was identified.

**Caller disposition after second focused recheck (`D8` narrow handoff attribution):**

- **D8 — Fixed:** Separated the three evidence attributions in [m4-handoff.md](../m4-handoff.md) so the absence of a short hitting-time guarantee is attributed to `bbpCover_prefix_quarter_interior_in_period`'s complete-period contract, `4 C(n)` and `F(n)` target-visit cancellation in $(3/4, 7/8)$ is attributed to the analytical arguments in [m4-one-sided-disjunctivity.md](../m4-one-sided-disjunctivity.md#32-barrier-b--piecewise-gate-1-carry-law-and-anti-phase-locking-on-4-cn-and-fn), and `checker_v3.py` is credited strictly with the $N = 36, 1 \le t < 240$ `A(n)` vs. `4 C(n)` numerical counts (`(6, 0, 0, 14, 0, 23)` vs. `(3, 0, 0, 0, 0, 14)`). Per the reviewer's disposition (*"High confidence in the finding and proposed wording correction. No additional computation is needed for this distinction"*), this non-substantive prose-attribution fix completes Cycle 2 review acceptance.

**Cycle summary.** Three complete responses (`01a2ab02`, `01a2ab0d`, `01a2ab17`).
Nine defects (`D1–D9`) fixed (`0` remaining defects, `0` Lean defects across all
three passes), five nonblocking improvements (`I1–I5`) implemented, four open
questions (`Q1–Q4`) resolved (`0` acceptance-blocking questions remaining).
`V`, `Hπ`, M4 and `PiHexadecimalDisjunctivity` remain open.

## Research cycle 3 and strategy review — 2026-12-25

### Advisory independent Astra strategy review (`01a2ab2d-4598-7132-a631-c8a2e91a8359` — separate from changed-file acceptance review)

- **Role & separation:** Advisory scheduled Cycle 3 Strategy Review under `docs/meta-proof-plan.md#strategy-review` (`gpt-6.3-astra`, fresh read-only context `01a2ab2d-4598-7132-a631-c8a2e91a8359`, `20,395` tokens, `5m46s`, exit `0`; OpenAI meter `35% → 35%`, credit balance `31793.4978140000` unchanged; packet `/tmp/pi-m4-cycle3-strategy-astra-20261225/strategy_packet.md`, SHA-256 `785f05e7356fd9732a2906f48c76c5d513ef2c59f3ff720254ff8a9402c0ddeb`). Carbon recorded its provisional portfolio ranking beforehand (`scratch/cycle3_provisional_strategy_ranking.md`, `5457` bytes, SHA-256 `71a869f67daa2fdfb5b1bf975a0d31005a8002a8c27ec61fb599952add0e81ae`). Per `docs/gemini-review.md#current-user-directed-reviewer-replacement`, this advisory strategy pass is **not** a changed-file acceptance review; a separate uninvolved `gpt-6.3-astra` acceptance reviewer audits the Cycle 3 changed-file patch below.
- **Verbatim advisory response (`/tmp/pi-m4-cycle3-strategy-astra-20261225/strategy_response.md`, `18001` bytes, `ends_with_nl=False`, `has_cr=False`, byte-identical unquoted SHA-256 `f4abb7f4d20770ba6f146cb8cc481d12604da8e0ad5935ace48f6ad5ed2f645a`):**

> # Independent M4 Strategy Review — Cycle 3
>
> ## Executive recommendation
>
> **Reopen initialized comparison through a higher-order rational approximation to the BBP tail.** The most promising join connects Cycle 1's rational shadows, Cycle 2's prime-power covering mechanism, and Cycle 3's integer multi-shift operators.
>
> There is a concrete construction that appears to give both an exponentially accurate rational approximation to the initialized orbit and an exponentially large prime-power grid in its complete period. It also admits an instructive rational telescoping control. This would provide a substantially sharper setting in which to investigate the remaining arithmetic obstruction.
>
> I would keep the existing suspensions on unguided short-window searches, forcing-blind perturbation estimates, and further Stoneham normality extensions.
>
> I also find a mathematical issue with the reported second Markov point in Cycle 3 that deserves correction.
>
> All new arguments below are independent paper-level assessments from the supplied evidence. They have not been kernel-checked.
>
> ## 1. Bottleneck reconstruction
>
> ### The shortest credible chain
>
> I would organize the next phase around the following implications.
>
> \[
> \begin{aligned}
> &\text{Arithmetic dispersion of initialized rational shadows}\\
> &\quad\Longrightarrow
> \text{near-maximal distinct-block growth on selected windows}\\
> &\quad\Longrightarrow
> \text{absence of an eventually forbidden word}\\
> &\quad\Longrightarrow V.
> \end{aligned}
> \]
>
> The middle implication is elementary and considerably weaker in its ultimate objective than a normality theorem.
>
> Suppose a hexadecimal word of length \(w\) is eventually absent. Then the number of distinct length-\(k\) words occurring sufficiently late satisfies
>
> \[
> p(k)\le
> 16^{k\bmod w}(16^w-1)^{\lfloor k/w\rfloor}.
> \]
>
> Consequently, it suffices to establish, on any sequence of windows escaping to infinity,
>
> \[
> \limsup_{k\to\infty}\frac{\log p_{\mathrm{window}}(k)}
> {k\log16}=1.
> \]
>
> This permits irregular windows, sparse subsequences of scales and highly nonuniform word frequencies. It also gives a quantitative hierarchy of intermediate results, beginning with positive exponential complexity.
>
> The existing shared-residual collision work is particularly relevant here.
>
> ### The single sharpest recurring obstacle
>
> **The missing information is arithmetic control of the initialized real phase over a growing, dynamically relevant range of shifts.**
>
> The previous cycles isolate different aspects of this same obstruction.
>
> | Available information | Remaining freedom |
> |---|---|
> | Large reduced denominators and prime support | The numerator can occupy exceptional real phases. |
> | Complete-period discrepancy | The initialized segment can lie entirely inside an exceptional portion of the period. |
> | Small or regular forcing | Accumulated perturbations can cancel frozen visits. |
> | Irrationality of every nonzero integer multiple | Different multipliers obtain their cofinal visits at unrelated times. |
> | Rational Wall-C rigidity | Exponential denominator growth does not determine real placement. |
> | Finite irrationality exponent | Low-complexity and missing-word orbits remain possible. |
>
> The decaying-dipole mirror pair makes this especially clear. Even substantial changes in prime support can coexist with essentially unchanged real prefix behavior.
>
> Cycle 3 supplies a useful exclusion of rational collapse. The next advance needs to distinguish the initialized BBP phase from **irrational, noncollapsing, digit-restricted phases**.
>
> ## 2. Overlooked join — accelerated initialized rational shadows
>
> Let
>
> \[
> S_N=\operatorname{bbpPartialSumRat}(N),\qquad
> \nabla S_N=S_N-S_{N-1}.
> \]
>
> For \(0\le k\le N\), define
>
> \[
> \boxed{
> R_{N,k}=\left(\frac{16}{15}\right)^k\nabla^k S_N.
> }
> \]
>
> This is a rationally normalized version of a Cycle 3 multi-shift operator. Its normalization is chosen to preserve the initialized exponential component exactly.
>
> ### A. Exponentially accurate shadow
>
> The BBP coefficient has the moment representation
>
> \[
> A(n)=\int_0^1x^{8n}P(x)\,dx,
> \qquad
> P(x)=4-2x^3-x^4-x^5,
> \]
>
> with \(0\le P(x)\le4\). Consequently,
>
> \[
> 16^N\pi-S_N
> =\int_0^1\frac{x^{8N}P(x)}{16x^{-8}-1}\,dx.
> \]
>
> Applying the normalized backward difference gives the exact remainder
>
> \[
> 16^N\pi-R_{N,k}
> =
> \left(-\frac{16}{15}\right)^k
> \int_0^1
> \frac{x^{8(N-k)}(1-x^8)^kP(x)}
> {16x^{-8}-1}\,dx.
> \]
>
> For \(k=\lfloor N/2\rfloor\), the elementary bound
> \(y(1-y)\le1/4\) yields
>
> \[
> \boxed{
> |16^N\pi-R_{N,k}|
> \le\frac4{15}\left(\frac4{15}\right)^k.
> }
> \]
>
> In particular, for all \(0\le t\le N/5\),
>
> \[
> |16^{N+t}\pi-16^tR_{N,k}|
> \le e^{-\Omega(N)}.
> \]
>
> This produces a single rational anchor that tracks a **linear-length initialized window**, with exponentially small error.
>
> It removes the need for a separate \(B_{N,t}\bmod1\) estimate over that window.
>
> ### B. A new prime-power covering mechanism
>
> Choose
>
> \[
> N=\frac{5^{2r}-1}{8},\qquad k=\lfloor N/2\rfloor.
> \]
>
> Among all BBP coefficient denominators through \(N\), the unique denominator divisible by \(5^{2r}\) is \(8N+1\). Its coefficient is \(4\).
>
> Therefore the terminal term in \(\nabla^k S_N\) has strictly dominant \(5\)-adic denominator, giving
>
> \[
> v_5(\nabla^k S_N)=-2r,
> \qquad
> v_5(R_{N,k})=-(2r+k).
> \]
>
> Write the reduced denominator of \(R_{N,k}\) as
>
> \[
> 5^{2r+k}D,\qquad 5\nmid D.
> \]
>
> The non-\(5\) part divides an appropriate product of \(3^k\) and the ordinary BBP denominator lcm. Thus
>
> \[
> v_5(\operatorname{ord}_D(16))=O(\log N).
> \]
>
> On the other hand,
>
> \[
> \operatorname{ord}_{5^{2r+k}}(16)=5^{2r+k-1}.
> \]
>
> The complete orbit consequently contains, while holding its non-\(5\) CRT component fixed, a translated uniform grid of size
>
> \[
> G_N=5^{k-O(\log N)}.
> \]
>
> For \(L=\lfloor N/5\rfloor\),
>
> \[
> G_N\gg16^L
> \]
>
> exponentially.
>
> This joins the long real shadow and the prime-power covering mechanism at compatible scales.
>
> ### C. The precise limitation
>
> Fix a word of length \(w\). The fraction of points in that conditional grid whose first \(L\) digits avoid the word is at most
>
> \[
> \left(1+\frac{16^L}{G_N}\right)
> (1-16^{-w})^{\lfloor L/w\rfloor}.
> \]
>
> For fixed \(w\), this is exponentially small in \(N\).
>
> The initialized numerator is one particular point of that grid. The counting estimate alone gives no guarantee about that point.
>
> There is an explicit control demonstrating the problem. Consider the telescoping Wall-C forcing
>
> \[
> A_*(n)=\frac{16}{8n+1}-\frac1{8n+9}.
> \]
>
> Its prefix is
>
> \[
> S_N^*=16^{N+1}-\frac1{8N+9}.
> \]
>
> At the same anchors, the \(j=1\) term of the backward difference has the unique maximal \(5\)-power denominator, with coefficient proportional to \(k\), which is a \(5\)-adic unit. The accelerated control therefore acquires the same large \(5\)-power mechanism while shadowing a rational orbit.
>
> **The proposed construction identifies a much smaller exceptional set, but still requires a theorem excluding the actual initialized numerator from persistent membership in it.**
>
> That distinction should be part of the milestone contract from the outset.
>
> ## 3. Ranked next investigations
>
> | Rank | Investigation | Expected value | Estimated cost |
> |---|---|---|---|
> | **1** | Accelerated rational shadows and conditional prime-power grids | High probability of a substantive new reduction | 1–2 cycles |
> | **2** | Initialized modular collision growth on accelerated windows | Highest direct proof impact, substantial mathematical uncertainty | 2–4 bounded cycles |
> | **3** | Correct the irrational survivor threshold and investigate substitution rigidity | High-confidence mathematical clarification, limited direct reach toward \(V\) | ½–1 cycle initially |
>
> ### Rank 1 — Accelerated shadow and exceptional-set theorem
>
> **Exact candidate.** Prove the construction in Section 2, including the simultaneous conclusions
>
> \[
> \begin{gathered}
> \sup_{0\le t\le N/5}
> |16^{N+t}\pi-16^tR_{N,k}|
> \le e^{-cN},\\
> G_N\ge 5^{N/2-O(\log N)},\\
> \frac{\#\{\text{conditional grid starts avoiding }u
> \text{ for }L\text{ digits}\}}{G_N}
> \le e^{-c_uN}
> \end{gathered}
> \]
>
> for every fixed word \(u\) and sufficiently large specified anchors.
>
> Include the telescoping control as a required negative result.
>
> **Countermodel gates.**
>
> - **Gate 1 and Gate 2.** The control explicitly tests how much of this mechanism survives rational telescoping and phase cancellation.
> - **Gate 3.** The construction uses the exact BBP moment identity and a specified terminal pole. Automaticity and irrationality measure alone cannot supply these identities.
> - **Gate 4.** The initialized moment identity fixes the exponential component. Arbitrary altered seeds introduce an uncontrolled exponential term. Piecewise dipoles do not automatically satisfy the same global moment identity.
>
> The candidate survives as a reduction. Its prime-power conclusion alone fails as a sufficient condition for visitation.
>
> **Cost.** Approximately 1–2 paper/checker cycles, modest exact-integer computation, and an estimated 500–1,200 Lean LOC if the integral, difference, and order-lifting infrastructure is reusable.
>
> **Main uncertainty.** The exact CRT interface and the cost of formalizing the order estimates. The tail estimate itself looks comparatively straightforward.
>
> **Suspension condition.** If the real shadow and grid cannot coexist at a common linear scale, reassess the normalization and anchor choice. Once the simultaneous theorem and control are established, suspend further grid enlargement unless it produces new information about the initialized point.
>
> ---
>
> ### Rank 2 — Initialized modular collisions and complexity growth
>
> This is the principal mathematical research direction I would pursue after the first reduction.
>
> Write the accelerated anchor in reduced form as \(P_N/Q_N\), and put
>
> \[
> L=\lfloor N/5\rfloor,\qquad
> H=16^{\lfloor\log_{16}L\rfloor}.
> \]
>
> Define the initialized near-collision count
>
> \[
> E_N(H)=
> \#\left\{0\le i<j<L:
> \left\|
> \frac{16^i(16^{j-i}-1)P_N}{Q_N}
> \right\|\le H^{-1}
> \right\}.
> \]
>
> **Exact candidate.** For every \(\varepsilon>0\), are there arbitrarily large specified anchors satisfying
>
> \[
> \boxed{E_N(H)\le L^{1+\varepsilon}?}
> \]
>
> A positive answer implies \(V\).
>
> Indeed, Cauchy–Schwarz gives at least
>
> \[
> \frac{L^2}{L+2E_N(H)}
> \]
>
> occupied \(H\)-adic cells of the rational window. Exponentially accurate shadowing loses at most a constant factor in occupied-cell counts. This yields the near-maximal complexity exponent required in Section 1.
>
> The criterion is sufficient and may impose stronger distributional behavior than strictly necessary. It provides a concrete starting point for weakening the hypothesis if needed.
>
> **First bounded intermediate question.** Can one prove any fixed power saving
>
> \[
> E_N(H)\le L^{2-\eta},
> \qquad \eta>0,
> \]
>
> cofinally, using an identity specific to the actual BBP numerator?
>
> Even this would establish positive exponential word complexity on the selected windows, a meaningful advance beyond irrational non-collapse.
>
> **Countermodel gates.**
>
> - **Gate 1 and Gate 2.** Accelerated shadows of rational limiting orbits have quadratic collision counts at sufficiently fine scales.
> - **Gate 3.** Automatic examples with linear subword complexity cannot satisfy the full criterion. The Kempner example also fails the required complexity growth.
> - **Gate 4.** The digit-restricted dipole models fail the full exponent criterion. The supplied new desert model offers a particularly strong test of whether a proposed estimate genuinely uses initialized arithmetic.
>
> The weaker power-saving pilot will not exclude every possible digit-restricted countermodel. Its status must remain explicitly intermediate.
>
> **Recommended first experiment.** Decompose the collision count by lag,
>
> \[
> E_N(H)=\sum_{h=1}^{L-1}
> \#\left\{i<L-h:
> \left\|16^i(16^h-1)P_N/Q_N\right\|
> \le H^{-1}\right\}.
> \]
>
> Compare the actual numerator against the telescoping control and the existing cancellation models. Investigate whether the BBP pole structure yields a usable bound on the aggregate of the exceptional lags.
>
> This gives Cycle 3's nonzero multiplier theorem a quantitative successor. The existing theorem treats each fixed \(16^h-1\) qualitatively. The collision criterion requires uniform information across a growing family of multipliers.
>
> **Cost.** Approximately 2–4 bounded research cycles, moderate exact modular computation, and perhaps 250–600 Lean LOC for the abstract collision-to-visitation implication. The arithmetic estimate should remain paper-first.
>
> **Main uncertainty.** A successful initialized numerator estimate could be comparably difficult to known digit-distribution problems for explicit constants.
>
> **Reversal condition.** If candidate bounds use only denominator size, local unit conditions, complete-period cancellation or irrationality measure, test them immediately against rational and digit-restricted controls. Suspend each refuted estimate. If no BBP-specific arithmetic distinction emerges after two substantive attempts, redirect toward the numerator identities themselves.
>
> ---
>
> ### Rank 3 — Correct the irrational survivor threshold
>
> The supplied evidence identifies
>
> \[
> \frac{271}{4352}
> \]
>
> as the second Markov point from the periodic family \((0F)^L0\).
>
> **That interpretation appears incorrect for unrestricted irrational orbits.** The family identifies a particular accumulation value.
>
> Let \(t=0110100110010110\ldots\) be the Thue–Morse sequence, and replace \(1\) by hexadecimal \(F\). Define
>
> \[
> \tau=0.0FF0F00FF00F0FF0\ldots_{16}.
> \]
>
> Then
>
> \[
> \frac1{17}
> <
> \frac{16}{257}
> <
> \tau
> <
> \frac{271}{4352}.
> \]
>
> The periodic orbit \((00FF)^\infty\) already realizes the intermediate value \(16/257\). More importantly, the irrational Thue–Morse orbit supplies a counterexample to the claimed irrational threshold.
>
> **Exact candidate.** Establish
>
> \[
> \inf_{\beta\notin\mathbb Q}
> \limsup_{n\to\infty}\|16^n\beta\|=\tau.
> \]
>
> There is a promising elementary desubstitution argument.
>
> 1. Below \(\tau\), an eventually surviving orbit has only digits \(0,F\).
> 2. Normalize complementary digit strings so that comparisons begin with \(0\).
> 3. The forbidden prefixes \(0111\), \(011011\), and \(0110101\), in binary notation, force consecutive equal-digit pairs to occur at a common parity.
> 4. An aperiodic surviving tail therefore admits Thue–Morse desubstitution \(0\mapsto01,\ 1\mapsto10\).
> 5. Iteration forces arbitrarily long normalized Thue–Morse prefixes, contradicting any fixed threshold strictly below \(\tau\).
>
> Conversely, aligned Thue–Morse suffixes reduce recursively by the same substitution. Unaligned normalized suffixes begin with \(00\) or \(010\), hence are smaller than \(011\ldots\). This supplies the proposed matching upper bound.
>
> **Countermodel gates.** This investigation deliberately tests Gate 3 at its exact extremal boundary. Gates 1 and 2 are excluded by irrationality. Gate 4 remains capable of producing restricted irrational survivors. The result would sharpen Cycle 3's unconditional theorem without resolving those broader countermodels.
>
> **Cost.** Approximately half to one paper/checker cycle. A complete Lean development of the substitution and survivor arguments could require 600–1,500 LOC.
>
> **Main uncertainty.** Endpoint classification and the treatment of eventually aligned tails.
>
> **Suspension condition.** Once the sharp threshold and counterexample are established, stop extending the survivor spectrum unless a subsequent argument connects the resulting rigid substitution classes to an independent arithmetic exclusion for \(\pi\).
>
> This correction is worthwhile even if the broader route remains suspended.
>
> ## 4. Recommended portfolio disposition
>
> | Existing direction | Recommendation |
> |---|---|
> | Dyadic initialized comparison | Reopen specifically through normalized high-order differences and long rational shadows. |
> | Cycle 2 prime-power cover | Retain and adapt to the newly manufactured \(5\)-power denominator. |
> | Unguided joint prefix/block searches | Keep suspended. |
> | Multi-shift non-collapse | Retain as an unconditional baseline and develop its quantitative aggregate counterpart. |
> | Shared-residual collision criterion | Promote to the principal downstream interface for initialized arithmetic. |
> | Wall-C rigidity | Retain as a structural filter and source of explicit controls. |
> | Hybrid exponential–Mahler B1 | Reconsider if survivor analysis produces a sufficiently narrow arithmetic class. |
> | B2 and dense smooth–rough A1 | Keep suspended pending an independently motivated new estimate. |
> | Further simplified-model normality | Keep frozen on the direct \(\pi\) track. |
>
> ## 5. Suggested Cycle 4 endpoint
>
> I recommend the following bounded research contract.
>
> > Establish or refute simultaneous exponential initialized shadowing and conditional prime-power covering for the normalized backward-difference BBP anchor. Derive the corresponding exceptional-set estimate, test it against the explicit telescoping control, and formulate the exact additional initialized numerator estimate needed for collision-based complexity growth.
>
> The acceptance record should distinguish four outcomes.
>
> 1. Exponential initialized shadowing.
> 2. Conditional prime-power covering at a compatible scale.
> 3. Exponentially small exceptional-set proportion.
> 4. Actual exclusion of persistent exceptional membership for the initialized BBP numerator.
>
> The first three appear accessible. The fourth remains the central open mathematical obligation.
>
> **Overall assessment.** Cycle 3 has materially improved the unconditional baseline and clarified why individual multiplier non-collapse is insufficient. The highest-value next move is to combine its operators with the earlier arithmetic covering machinery in a way that preserves initialization over a substantially longer interval. That would isolate a concrete numerator-distribution problem and provide a measurable progression toward \(V\), while preserving the unchanged target and all four countermodel gates.
### Independent Astra changed-file acceptance review — Cycle 3

#### Initial changed-file acceptance review (`01a2ab3d-51ac-7532-862c-6ff4f5506bde`)

- **Reviewer identity & separation:** Fresh, uninvolved `gpt-6.3-astra` session `01a2ab3d-51ac-7532-862c-6ff4f5506bde` (`codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --ephemeral -s read-only`, `2m43s`, `90,881` tokens, exit `0`; OpenAI meter `35% → 35%`, credit balance `31793.4978140000` unchanged). Completely separate from the advisory Cycle 3 Strategy Review session `01a2ab2d-4598-7132-a631-c8a2e91a8359`.
- **Reviewed baseline, scope & exact hashes:** Baseline `abab035240db82c2dbfa8d22d7ee93783feedd9b`; 9 task-owned paths (`PiDisjunctivity.lean`, `PiDisjunctivity/BBP/MultiShiftNonCollapse.lean` [10 public theorems including `tendsto_bbpMultiShiftTail`, 13-module recursive `PiDisjunctivity.*` import closure], `Test.lean`, `docs/agy-reports/m4-continuation-review.md`, `docs/m4-handoff.md`, `docs/m4-multishift-noncollapse.md`, `docs/proof-blueprint.md`, `docs/proof-plan.md`, `docs/research-log.md`); `prepare_review.py` initial staged diff `/tmp/pi-m4-cycle3-review-20261225/diff.patch` (`104,695` bytes, SHA-256 `545b61dbbf47942fb66a59684b6ae2028ab124e42674c920d4c15602fa7a6b2c`); inline packet `/tmp/pi-m4-cycle3-review-20261225/full_packet.md` (`266,756` bytes, SHA-256 `f1698f44fe7eda5a8e709d2431628ee6f853e176aa894a215ab1c82f54144674`).
- **Full guides supplied at baseline `abab035`:**
  - `AGENTS.md` (SHA-256 `196eaccb19baf890bd66b9c6ba9a440d7d61f58fbae9ea111b4f9066829fef77`)
  - `docs/gemini-review.md` (SHA-256 `aa856abbedc38d74427347cc2a78702632ddb287e3bd7a725c8b7919b4894b22`)
  - `docs/code-reviews/lean-adversarial-review-prompt.md` (SHA-256 `5e1ed89a9548069129a6ca36272679c7f608b255767dc656e92363937c89e289`)
  - `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` (SHA-256 `01bfcae91c73174f7a6b7c88aac7df8174e4283db5b7d8ae580fcd6963b7c251`)
  - `docs/meta-proof-plan.md` (SHA-256 `cf67cd0688e4baee386a7c359abb5a1bd908e4d989dcfdec79d683a45ddaf37e`)
- **Verbatim response (`/tmp/pi-m4-cycle3-review-20261225/review_response.md`, `14639` bytes, `ends_with_nl=False`, `has_cr=False`, byte-identical unquoted SHA-256 `30ed8b258febe2990dbd98ad41d7378bc99ea492ec01c4d1221c6401e28c444f`):**

> ## 1. Verdict
>
> **Changes requested before acceptance.** The ten Lean theorems support the intended visitation equivalence, unconditional non-collapse bound, and two specific Wall-C separations. I found no Lean statement, indexing, or trust defect in the supplied patch.
>
> The mathematical documentation overstates several conclusions. In particular, the mirror countermodel has a narrower scope than claimed, and the accelerated-shadow argument needs a boundary correction before it transfers word avoidance to the rational grid. The proposed strategy remains promising. **V, Hπ, M4, and π disjunctivity remain open.**
>
> ## 2. Defects
>
> ### D1 — The irrational threshold is incorrectly described as sharp
> **Severity:** Major mathematical-meaning defect. High confidence.
>
> **Locations:** `PiDisjunctivity/BBP/MultiShiftNonCollapse.lean:18–29,119–121`, `docs/m4-multishift-noncollapse.md:1,28–34`, `docs/proof-blueprint.md:108`, `docs/m4-handoff.md:68–73`, `docs/research-log.md:9563`.
>
> The irrational theorem establishes cofinal visits for every \(\delta<1/17\). The rational two-cycle demonstrates failure at equality for a different class of inputs. It cannot establish optimality among irrational inputs.
>
> Indeed, there is an elementary strict improvement for irrational inputs. Suppose an orbit eventually stays within \(3/50\) of the integers. Choose signed nearest-integer errors \(e_n\) with
> \[
> |e_n|\le 3/50,\qquad e_{n+1}=16e_n-j_n,\quad j_n\in\{-1,0,1\}.
> \]
> A nonzero \(j_n\) forces a sign change and \(|e_{n+1}|\ge1/25\). Subsequently every step must change sign, since multiplication by 16 without an integer correction would leave the permitted range. The resulting magnitudes satisfy \(a_{n+1}=1-16a_n\). Boundedness forces \(a_n=1/17\), hence rationality. If no correction ever occurs, boundedness forces zero error, again giving rationality.
>
> Thus even \(\delta=3/50>1/17\) works for irrational inputs.
>
> **Repair:** Describe the checked result as a sufficient irrational non-collapse bound. Describe \(1/17\) as the sharp uniform boundary for orbits that never become integral, with the rational two-cycle witnessing the endpoint failure. Keep the unrestricted irrational extremal problem separate. No Lean theorem statement needs weakening or replacement.
>
> ### D2 — The periodic starting values have the wrong stated limit
> **Severity:** Major factual defect. High confidence.
>
> **Locations:** `docs/m4-multishift-noncollapse.md:46–49` and embedded checker description in §5.
>
> The displayed starting values satisfy
> \[
> x_L=\frac{16^{2L+1}-16}{17(16^{2L+1}-1)}
> \longrightarrow\frac1{17}.
> \]
> The checker instead compares the **maximum distance to an integer over the periodic orbit** with \(271/4352\).
>
> In fact, the maximizing rotation starts with the final \(F0\) followed by the original periodic expansion. Its distance is
> \[
> \frac1{16}-\frac{x_L}{256}
> \longrightarrow\frac{271}{4352}.
> \]
>
> **Repair:** Introduce \(m_L=\max_{0\le n<2L+1}\|16^nx_L\|\) and attribute the accumulation value to \(m_L\). Correct the embedded checker description and any associated source hash if its source changes. The finite arithmetic test itself compares the appropriate quantity.
>
> ### D3 — The mirror countermodel does not establish unrestricted coprime top-octave pairing
> **Severity:** Major countermodel-scope defect. High confidence.
>
> **Locations:** `docs/m4-multishift-noncollapse.md:5,50–55`, `docs/proof-plan.md:586`, `docs/m4-handoff.md:49–55`, `docs/research-log.md:9560–9568`.
>
> The checker deliberately tests denominator separation only at desert indices. The proposed pair fails the stronger all-index property.
>
> Take \(n=40\), the first active index for \(k=2\). Then
> \[
> 16^3+1=4097=17\cdot241,\qquad 241\in(163,327].
> \]
> The dipole contribution makes \(241\mid\operatorname{den}(S_{40}^{(D)})\). For \(4C\), the unique pole divisible by 241 occurs at \(8\cdot30+1=241\). In the local residue calculation,
> \[
> 241S_{40}^{(D)}\equiv17^{-1}\equiv156,\qquad
> 241S_{40}^{(4C)}\equiv4\cdot16^{10}\equiv177\pmod{241}.
> \]
> Their difference is nonzero modulo 241. Consequently, **both** mirror denominators contain 241.
>
> Even on desert indices, the dipole side has no top-octave primes. This does not reproduce the actual BBP pair’s complementary residue-class allocation.
>
> **Repair:** State the precise refuted implication using cofinal desert indices, or another explicitly justified index set. Preserve all-index coprimality and the actual residue-class partition as untested stronger hypotheses. Add the \(n=40,p=241\) negative control to the caller’s checker. Reassess the associated suspension wording against that narrower result.
>
> ### D4 — Exponential shadowing alone does not transfer exact digit avoidance
> **Severity:** Major gap in the advertised paper reduction. High confidence.
>
> **Locations:** `docs/m4-multishift-noncollapse.md:64–69`, `docs/proof-plan.md:585`, `docs/m4-handoff.md:73–76`, `docs/research-log.md:9567–9570`.
>
> The grid count in the advisory response bounds rational starting points whose own first \(L\) digits avoid a word. A nearby real orbit can have different digits across a cylinder boundary.
>
> The supplied telescoping control illustrates the issue directly. For even \(k\),
> \[
> R^*_{N,k}=16^{N+1}-
> (16/15)^k\int_0^1 x^{8(N-k)+8}(1-x^8)^k\,dx.
> \]
> The rational shadow lies strictly below an integer. For sufficiently large such anchors its first hexadecimal digit is \(F\), whereas the exact integer orbit has digit \(0\). The specified anchors include even \(k\), for example \(r=3\).
>
> **Repair:** Enlarge the avoiding cylinders by the real approximation error on the circle. With \(b_N=(4/15)^{k+1}\), a sufficient bound for the proportion of rational grid starts compatible with actual avoidance is
> \[
> \left(1+2\cdot16^L b_N+\frac{16^L}{G_N}\right)
> (1-16^{-w})^{\lfloor L/w\rfloor}.
> \]
> This follows by covering each avoiding length-\(L\) cylinder by its \(b_N\)-neighborhood and using the translated-grid count. Both added losses decay exponentially at the proposed scales. State this distinction in the Cycle 4 contract and verify the control’s boundary behavior. The repair is a paper argument, untested in Lean.
>
> ### D5 — The blueprint overstates the interval range of the checked separations
> **Severity:** Moderate status defect. High confidence.
>
> **Location:** `docs/proof-blueprint.md:108`, with related shorthand in `docs/research-log.md:9561–9565`.
>
> The status column claims separation on \((\delta,1-\delta)\) for \(\delta<1/17\). The two avoidance declarations establish avoidance of the particular interval \((1/18,17/18)\), under their respective index bounds.
>
> For negative \(\delta\), every fractional part belongs to \((\delta,1-\delta)\), so the stated general separation is impossible. The broader BBP visitation theorem remains correct.
>
> **Repair:** State the two separations at \(\delta=1/18\), retaining \(n\ge1\) and \(n\ge15\). If desired, interval inclusion also gives separation for \(1/18\le\delta<1/17\). Keep the full range exclusively on the positive visitation result.
>
> ### D6 — The revised Priority 1 table row contains unescaped Markdown separators
> **Severity:** Moderate documentation defect. High confidence.
>
> **Location:** `docs/proof-plan.md:585`.
>
> The inline absolute-value expression contains literal `|` characters inside a Markdown table cell. GitHub-flavored Markdown requires these to be escaped even inside code spans. The new row can split into unintended columns and obscure its decision and trigger.
>
> **Repair:** Use `abs(...)` or escaped pipes. Have the caller inspect the rendered three-column row. The supplied documentation-check receipt does not establish rendering correctness.
>
> ## 3. Nonblocking improvements
>
> ### I1 — Make the Thue–Morse evidence self-contained
>
> **Location:** `docs/m4-multishift-noncollapse.md:46–49,329`.
>
> The 60-digit enclosure establishes the numerical hierarchy. The 40 sampled suffixes do not establish the all-shifts survivor inequality or irrationality. The advisory response supplies the beginnings of a suitable argument.
>
> Add a short paper proof using the normalized suffixes. Even-start suffixes reduce under the order-preserving Thue–Morse substitution. Odd-start normalized suffixes begin with \(00\) or \(010\), hence lie below the reference prefix \(011\). Include the usual aperiodicity argument from \(t_{2n}=t_n\), \(t_{2n+1}=1-t_n\).
>
> This would substantiate the counterexample independently of finite sampling while leaving the proposed matching infimum theorem open.
>
> ### I2 — Distinguish the denominator modulus from the conditional grid cardinality
>
> **Locations:** `docs/m4-multishift-noncollapse.md:67–69`, `docs/m4-handoff.md:73–76`, `docs/research-log.md:9570`.
>
> Write \(Q=5^aD\), \(a=2r+k\), and explicitly establish that \(D\) is odd and coprime to 5. The conditional grid size is
> \[
> G=5^{\max(0,a-1-v_5(\operatorname{ord}_D(16)))}.
> \]
> The modulus \(5^a\) and grid cardinality differ. Likewise, \(v_5(\operatorname{den}R)=43\) means \(v_5(R)=-43\).
>
> This gives Cycle 4 an exact testable interface and removes ambiguity from the handoff’s shorthand.
>
> ### I3 — Use a discriminating collision pilot
>
> **Locations:** `docs/proof-plan.md:586`, `docs/m4-multishift-noncollapse.md:64–69`, advisory Rank 2.
>
> The existing \(N=78\) pilot gives \(L=15\) and \(H=1\). Every pair qualifies as a near collision, so this anchor cannot discriminate between candidate numerator-distribution mechanisms.
>
> For the later collision investigation, use \(r=3\), giving \(N=1953\), \(L=390\), \(H=256\). Record exact lag counts against the telescoping control. Require a justified shadow estimate before interpreting accelerated windows for other countermodels.
>
> This is a later-scope recommendation. Its cost is modest relative to developing a formal collision theory, and its effect on the open arithmetic estimate is uncertain.
>
> ### I4 — Extend the boundary audit to nonempty zero and negative multipliers
>
> **Location:** `Test.lean:4745–4780`.
>
> The current concrete cases exercise the empty multiplier and two positive multipliers. Add \(u=(-16,1)\), which is nonempty with \(M_u=0\), and a negative multiplier such as \(u=(-1)\). Explicitly instantiate the visitation equivalence or non-collapse theorem in the latter case.
>
> This tests the actual nonzero-polynomial condition and signed scaling. The existing proofs already appear to support these cases.
>
> ### I5 — Reconcile the public names and pre-acceptance status
>
> **Locations:** `PiDisjunctivity/BBP/MultiShiftNonCollapse.lean:79`, `docs/proof-blueprint.md:108`, review request’s intended contracts and exclusions.
>
> The declaration is `tendsto_bbpMultiShiftTail`, whereas the request uses `bbpMultiShiftTail_tendsto_zero`. The supplied blueprint row says **Kernel checked** and links to an advisory record. The request describes an explicit pending-review marker that is absent from this diff.
>
> Use the actual declaration name in the review record and make the pending acceptance state explicit until the findings are resolved. Neither discrepancy indicates a failed Lean proof.
>
> ## 4. Open questions or missing evidence
>
> ### Q1 — What exact mirror-pair hypothesis was the investigation intended to retire?
>
> **Locations:** `docs/research-log.md:9561`, `docs/proof-plan.md:586`, `docs/m4-multishift-noncollapse.md:54`.
>
> The distinction matters for D3. Was the test intended to require coprimality at every sufficiently large index, at cofinally many indices, or on a specified anchor family with the actual BBP residue-class allocation?
>
> **Smallest check:** State the quantified candidate explicitly and compare it with the desert-index theorem and the \(n=40\) calculation. The broad retirement decision remains unsupported until this is resolved.
>
> ### Q2 — Exact review-packet identity remains caller-supplied
>
> **Locations:** Review scope header, `docs/agy-reports/m4-continuation-review.md:11153–11158`.
>
> The read-only shell host was unavailable. I therefore used the authorized inline packet. I could not independently compare the live index with the supplied diff or recompute the advisory-response and checker hashes.
>
> **Smallest check:** Retain the caller’s scoped-diff and byte-preservation receipts against the reviewed revision, and regenerate the scoped hash for the follow-up patch. This is an evidence limitation, independent of the mathematical findings.
>
> ## 5. Coverage and limitations
>
> I reviewed the nine-file inline diff against baseline `abab035240db82c2dbfa8d22d7ee93783feedd9b`, supplied SHA-256 `545b61dbbf47942fb66a59684b6ae2028ab124e42674c920d4c15602fa7a6b2c`. I applied the full supplied `AGENTS.md`, `docs/gemini-review.md`, both adversarial guides, and `docs/meta-proof-plan.md` at the stated revisions.
>
> | Obligation | Independent assessment |
> |---|---|
> | Multi-shift split and decay | Correct inclusive indexing, integer weights, and fixed finite-vector quantification. |
> | Visitation equivalence | Correct signed-error transfer and nonzero rational-affine invariance. The recurrence uses \(n+1\) throughout. |
> | Irrational non-collapse | Correct sufficient bound, including nonpositive \(\delta\). Sharpness terminology requires D1. |
> | Gate 1 and Gate 2 | Correct specific differences, index bounds, and integer term \(390\cdot16^{n+1}\). |
> | Lean audits | All ten public declarations have explicit full-type applications and guarded standard-axiom audits in the patch. |
> | Accelerated shadow | The moment identity, difference normalization, terminal-pole argument and telescoping-control valuation are mathematically credible. D4 affects the avoidance transfer. |
> | Collision criterion | The proposed near-linear collision bound would yield the requisite complexity exponent. The initialized numerator estimate remains open. |
> | Strategy reconciliation | The recorded priorities accurately reflect the advisory ranking and its departure from Carbon’s provisional ranking, subject to D3 and D4. The advisory session is correctly distinguished from acceptance review. |
>
> I independently inspected the supplied source, definitions, proof dependencies, arithmetic-checker logic, strategy assessments, and mathematical arguments. I did not execute Lean, the checker, documentation tests, or other probes. The build, 323 guarded audits, documentation checks, 39 tests, diff checks and exact arithmetic execution remain **caller receipts**.
>
> **Acceptance disposition:** Six defects, five nonblocking improvements, and two evidence questions. A focused follow-up is required for the substantive mathematical corrections. The Lean results themselves are worth retaining.

**Caller dispositions on initial acceptance review (`01a2ab3d-51ac-7532-862c-6ff4f5506bde`):**

- **D1 (Irrational non-collapse bound vs. never-eventually-integral threshold sharpness) — Implemented:** Updated module/declaration docstrings in [MultiShiftNonCollapse.lean](../../PiDisjunctivity/BBP/MultiShiftNonCollapse.lean) and all prose in [m4-multishift-noncollapse.md](../m4-multishift-noncollapse.md), [proof-blueprint.md](../proof-blueprint.md), [proof-plan.md](../proof-plan.md), [m4-handoff.md](../m4-handoff.md), and [research-log.md](../research-log.md) to describe $\delta < 1/17$ (`irrational_cofinal_fract_mem_Ioo`) as a *sufficient* irrational non-collapse bound and $1/17$ as the sharp uniform boundary across never-eventually-integral real orbits ($\beta \notin \mathbb{Z}[1/2]$, witnessed by the rational two-cycle `rat_one_div_seventeen_fract_not_mem_Ioo`), explicitly noting $\delta = 3/50 > 1/17$ and keeping the unrestricted irrational extremal problem ($\tau_{\mathrm{TM}}$) separate.
- **D2 (Periodic `(0F)^L 0` starting value limit vs. maximum orbit distance $m_L$) — Implemented:** Updated [m4-multishift-noncollapse.md](../m4-multishift-noncollapse.md) (§3.1 and embedded `checker_v3.py`, SHA-256 `30b14a4a415656da46489825d3b6ca94b5edb1a63a61b30517f6cc874df452b3`) to distinguish $x_L \to 1/17$ from $m_L = \max_{0 \le n < 2L+1} \operatorname{dist}(16^n x_L, \mathbb{Z}) = \frac{1}{16} - \frac{x_L}{256} \to \frac{271}{4352}$, asserting both identities in `checker_v3.py`.
- **D3 (Mirror countermodel scope: desert-index coprimality vs. active $n = 40, p = 241$ shared prime) — Implemented:** Narrowed the retired implication across [m4-multishift-noncollapse.md](../m4-multishift-noncollapse.md), [proof-plan.md](../proof-plan.md), [m4-handoff.md](../m4-handoff.md), and [research-log.md](../research-log.md) to *cofinal desert-index top-octave denominator coprimality without global $c_n \in \mathbb{Q}(n)$ or complementary top-octave residue-class allocation*, explicitly retaining all-index top-octave coprimality and actual BBP's $\{1, 5\}$ vs. $\{3, 7\} \pmod 8$ top-octave residue-class partition (corrected per Recheck 1 `D7` below) as stronger untested hypotheses, and added the exact non-desert $n = 40, p = 241 \in (163, 327]$ check ($\gcd(\operatorname{den}(S_{40}^{(D)}), \operatorname{den}(S_{40}^{(D - 4C)})) = 20485 = 5 \cdot 17 \cdot 241$) to `checker_v3.py`.
- **D4 (Boundary-thickened cylinder transfer for exponential shadows & even-$k$ `A_*` control) — Implemented:** Added the $b_N$-thickened ($b_N = (4/15)^{k+1}$) cylinder-neighborhood bound $(1 + 2 \cdot 16^L b_N + 16^L / G_N)(1 - 16^{-w})^{\lfloor L/w \rfloor}$ (noting exponential decay of both $16^L b_N = O((262144/759375)^{N/10})$ and $16^L / G_N = O((256/3125)^{N/10} N^{O(1)})$ at $L = \lfloor N/5 \rfloor, k = \lfloor N/2 \rfloor$) across [m4-multishift-noncollapse.md](../m4-multishift-noncollapse.md), [proof-plan.md](../proof-plan.md), [m4-handoff.md](../m4-handoff.md), and [research-log.md](../research-log.md), and verified even-$k$ leading-digit `F` vs. `0` cylinder-boundary crossing on $R_{N,k}^*$ for $(N, k) \in \{(4, 2), (8, 4), (12, 6)\}$ in `checker_v3.py`.
- **D5 (Separation interval range in Blueprint and research log) — Implemented:** Updated [proof-blueprint.md](../proof-blueprint.md) and [research-log.md](../research-log.md) so `nullBBPFour_shift1_not_mem_Ioo` ($n \ge 1$) and `wallCF_shift3_not_mem_Ioo` ($n \ge 15$) are stated specifically on $(1/18, 17/18)$ (and hence $(\delta, 1 - \delta)$ for $1/18 \le \delta < 1/17$), keeping universal $\delta < 1/17$ exclusively on the positive BBP/irrational visitation theorems.
- **D6 (Unescaped Markdown pipe separators in Priority 1 table cell) — Implemented:** Replaced literal `|...|` inside the Priority 1 Markdown table cell in [proof-plan.md](../proof-plan.md) with `abs(16^(N+t) π - 16^t R_{N,k})` and verified zero unescaped ASCII `|` separators inside every cell of the priority table.
- **I1 (Self-contained Thue–Morse irrationality and all-shifts upper-bound proof) — Implemented:** Added a complete elementary proof in [m4-multishift-noncollapse.md](../m4-multishift-noncollapse.md#3-4-gate-boundary-analysis-thuemorse-irrational-threshold-and-decaying-dipole-mirror-pair) proving aperiodicity/irrationality of $\tau_{\mathrm{TM}}$ and $\operatorname{dist}(16^n \tau_{\mathrm{TM}}, \mathbb{Z}) = \sigma(n) \le \tau_{\mathrm{TM}}$ for all $n \in \mathbb{N}$ via strong induction $w^{(n)} \le_{\mathrm{lex}} w^{(0)}$ under $\Phi(0) = 01, \Phi(1) = 10$ (even $n$) and $(w^{(2k+1)}(0), w^{(2k+1)}(1), w^{(2k+1)}(2)) \in \{001, 010\} <_{\mathrm{lex}} 011$ (odd $n$).
- **I2 (Denominator modulus $5^a$ vs. odd coprime cofactor $D_N$ and conditional grid cardinality $G_N$) — Implemented:** Proved $Q_N = \operatorname{den}(R_{N,k}) = 5^a D_N$ ($a = 2r + k = v_5(Q_N) = -v_5(R_{N,k})$, $\gcd(D_N, 10) = 1$ for $k \ge 1$) and stated the exact conditional grid cardinality $G_N = 5^{\max(0, a - 1 - v_5(\operatorname{ord}_{D_N}(16)))}$ across [m4-multishift-noncollapse.md](../m4-multishift-noncollapse.md), [proof-plan.md](../proof-plan.md), [m4-handoff.md](../m4-handoff.md), and [research-log.md](../research-log.md), verifying $Q_{78} = 5^{43} D_{78}$, $\gcd(D_{78}, 10) = 1$, $v_5(\operatorname{ord}_{D_{78}}(16)) = 2$, and $G_{78} = 5^{40} > 16^{15}$ in `checker_v3.py`.
- **I3 (Discriminating $r \ge 3$ anchor for downstream Rank-2 collision pilot $E_N(H)$) — Implemented (and scheduled for downstream Priority 2):** Explicitly recorded in [m4-multishift-noncollapse.md](../m4-multishift-noncollapse.md) and [proof-plan.md](../proof-plan.md) that $r = 2$ ($N = 78, L = 15$) has $H = 16^{\lfloor \log_{16} 15 \rfloor} = 1$, so $r \ge 3$ ($N = 1953, k = 976, L = 390, H = 256$) is the first discriminating anchor for lag-decomposed collision counts $E_N(H)$.
- **I4 (Extend `Test.lean` boundary audit to nonempty zero and negative multipliers) — Implemented:** Added `u = ![-16, 1]` ($d = 2, M_u = 0$) and `u = ![-1]` ($d = 1, M_u = -1$) to `MultiShiftNonCollapseAudit` in [Test.lean](../../Test.lean), explicitly instantiating both `bbpMultiShift_hitsOpenIntervals_late_iff` and `bbpMultiShiftPrefix_cofinal_mem_Ioo` at $u = ![-1]$.
- **I5 (Reconcile `tendsto_bbpMultiShiftTail` declaration name and pre-acceptance Blueprint status) — Implemented:** Recorded the exact Lean declaration name `tendsto_bbpMultiShiftTail` in this review record and follow-up packet, and marked the Blueprint row in [proof-blueprint.md](../proof-blueprint.md) explicitly `*Kernel checked; pending independent review*` pending completion of the focused follow-up recheck.
- **Q1 (Exact mirror-pair hypothesis retired vs. stronger untested hypotheses) — Resolved:** Explicitly quantified the retired hypothesis (cofinal desert-index top-octave denominator coprimality without global $c_n \in \mathbb{Q}(n)$ or complementary top-octave residue-class allocation) and contrasted it with the $n = 40, p = 241$ shared-prime calculation and untested all-index / residue-partitioned hypotheses (see **D3** above).
- **Q2 (Caller-supplied packet & scoped-diff receipts) — Resolved (with inherent inline-mode limitation retained):** Retained the initial `prepare_review.py` scoped-diff receipt (`545b61dbbf47942fb66a59684b6ae2028ab124e42674c920d4c15602fa7a6b2c`), byte-identical `strategy_response.md` (`f4abb7f4d20770ba6f146cb8cc481d12604da8e0ad5935ace48f6ad5ed2f645a`) and `checker_v3.py` (`30b14a4a415656da46489825d3b6ca94b5edb1a63a61b30517f6cc874df452b3`) hashes, and regenerated the exact `prepare_review.py` scoped diff hash for the focused follow-up recheck below.
#### Focused follow-up recheck 1 (`01a2ab4c-9dab-7b92-8520-1376eff3f3b7`)

- **Reviewer identity & scope:** Fresh read-only `gpt-6.3-astra` session `01a2ab4c-9dab-7b92-8520-1376eff3f3b7` (`2m20s`, `97,411` tokens, exit `0`; OpenAI meter `35% → 35%`, credit balance `31793.4978140000` unchanged). Inspected the 9-file updated staged diff `/tmp/pi-m4-cycle3-recheck-20261225/diff.patch` (`143,989` bytes, SHA-256 `e1e9cd280a7d1878588eca54ce70436e9433369d01c5169f2f31293d7feda4c4`, inline packet `/tmp/pi-m4-cycle3-recheck-20261225/recheck_packet.md`, `283,856` bytes, SHA-256 `9df2211d96c69f4f77bc385bbb39b1aaa1141770a222eca3b48f61cf36b26eeb`) against baseline `abab035240db82c2dbfa8d22d7ee93783feedd9b` with all 5 full guides at unchanged hashes.
- **Verbatim response (`/tmp/pi-m4-cycle3-recheck-20261225/recheck_response.md`, `12259` bytes, `ends_with_nl=False`, `has_cr=False`, byte-identical unquoted SHA-256 `f21db3a645067dfdfa56f9f8be15aa19808ebc7a439c8ec94087331e7a32853b`):**

> ## 1. Verdict
>
> **Changes requested before acceptance.** The ten Lean theorems and their expanded audits withstand the focused recheck. The Thue–Morse proof, exact conditional grid cardinality, and boundary-thickened cylinder argument are mathematically sound.
>
> Five original defects are resolved. D3 has a remaining endpoint error, and I found three additional documentation or mathematical-meaning defects. None invalidates the Lean results or requires abandoning the proposed Cycle 4 strategy.
>
> **V, Hπ, M4, and π disjunctivity remain open.**
>
> ## 2. Defects
>
> ### Remaining D3 — The desert-index statement incorrectly includes zero
>
> **Severity:** Moderate mathematical defect. High confidence.
>
> **Location:** `docs/m4-multishift-noncollapse.md`, §3.2, especially the third bullet.
>
> The revised statement quantifies over every desert index outside the active intervals. This includes \(n=0\), where
>
> \[
> S_0^{(D)}=\frac15,\qquad
> S_0^{(4C)}=\frac4{105},\qquad
> S_0^{(D_{\rm mir})}=\frac{17}{105}.
> \]
>
> The prime \(5\in(3,7]\) divides both reduced denominators. Moreover, \(17/105<1/6\).
>
> The checker correctly starts at \(n=1\). The paper statement needs the same restriction.
>
> **Repair:** Explicitly restrict the desert-index denominator statement and the common \((1/6,4/15)\) containment to \(n\ge1\). Permanent avoidance of \([1/3,1)\) remains true, including zero.
>
> The intended cofinal counterexample survives this correction. The \(n=40\) negative control also checks out.
>
> ### New D7 — Incorrect complementary BBP residue classes
>
> **Severity:** Major mathematical-meaning defect. High confidence.
>
> **Locations:** `docs/m4-multishift-noncollapse.md`, §3.2, and the D3 caller disposition in `docs/agy-reports/m4-continuation-review.md`.
>
> The updated text describes the actual BBP allocation as \(1\bmod8\) versus \(5,7\bmod8\). The supplied coefficient definitions give a different partition.
>
> For an odd prime \(4n+3<p\le8n+7\), no multiple \(2p\) can occur among the relevant denominators. Consequently, the odd denominator classes give the following allocation.
>
> | Prefix | Top-octave prime classes modulo 8 |
> |---|---|
> | \(A\) | \(1,5\) |
> | \(A-4C\) | \(3,7\) |
>
> For example, at \(n=1\), \(p=13\) occurs in the original BBP coefficient through \(-1/13\), and \(p=11\) occurs in the mirror through \(2/11\).
>
> **Repair:** Correct the partition to \(\{1,5\}\) versus \(\{3,7\}\) wherever the current mathematical assessment specifies it. Preserve historical verbatim reviewer responses.
>
> This matters because the corrected partition is precisely the stronger arithmetic structure that the decaying-dipole countermodel does not reproduce.
>
> ### New D8 — The asserted prime-power bound on \(D_N\) is false
>
> **Severity:** Major defect in the paper derivation. High confidence. The intended grid-growth conclusion remains valid.
>
> **Location:** `docs/m4-multishift-noncollapse.md`, §4.2, final paragraph.
>
> The text claims that non-\(5\) prime-power divisors of \(D_N\) are bounded by \(8N+7\). The normalization \(15^{-k}\) introduces additional powers of \(3\), so this assertion does not follow from the BBP denominator bound.
>
> There is an explicit counterexample at the supplied anchor \(N=78,\ k=39\).
>
> Write
>
> \[
> F_t=[x^t]\frac{(1-x)^{39}}{1-16x},
> \qquad
> \nabla^{39}S_{78}=\sum_{m=0}^{78}F_{78-m}A(m).
> \]
>
> Modulo \(3\), the generating function reduces to \((1-x)^{38}\). Modulo \(9\), it reduces to
> \[
> (1-x)^{38}+15x(1-x)^{37}.
> \]
>
> These give
>
> \[
> F_{18}\equiv6\pmod9,\quad
> F_{38}\equiv1\pmod3,\quad
> F_{28}\equiv2\pmod3,\quad
> F_{68}\equiv0\pmod3.
> \]
>
> The only relevant coefficient denominators divisible by \(81\) are \(81,324,405,486\). Therefore
>
> \[
> 81\nabla^{39}S_{78}
> \equiv
> -\frac{F_{38}}2-\frac{F_{28}}5-\frac{F_{18}}6
> \equiv2\pmod3.
> \]
>
> Thus \(v_3(\nabla^{39}S_{78})=-4\), giving \(v_3(D_{78})=43\). In particular, \(3^{43}>631=8N+7\).
>
> **Repair:** Bound the underlying primes instead. Every prime \(p\mid D_N\) satisfies \(p\le8N+7\), including the normalization prime \(3\). For every \(p^e\parallel D_N\),
>
> \[
> \operatorname{ord}_{p^e}(16)\mid p^{e-1}(p-1),
> \]
>
> and \(p\ne5\). Hence
>
> \[
> v_5(\operatorname{ord}_{D_N}(16))
> \le \max_{p\mid D_N}v_5(p-1)
> \le\log_5(8N+7).
> \]
>
> This establishes the intended growth estimate without requiring a bound on the prime powers.
>
> The repair is a paper argument. I did not execute it. The smallest caller check for the explicit counterexample is to evaluate the exponent of \(3\) in the existing checker’s `D_78`.
>
> ### New D9 — The closing kernel-status statement is too broad
>
> **Severity:** Moderate status defect. High confidence.
>
> **Location:** `docs/m4-multishift-noncollapse.md`, final paragraph of §5.
>
> The statement that all universal theorems in §§1–2 are kernel-checked includes mathematical extensions absent from the ten audited declarations.
>
> In particular, §2 discusses both the uniform positive result for never-eventually-integral real orbits and the improved irrational bound \(\delta=3/50\). The supplied Lean module establishes the sufficient irrational bound below \(1/17\) and the rational endpoint counterexample. It contains neither of those additional universal statements.
>
> Both extensions have credible elementary arguments. Their evidence level needs to remain explicit.
>
> **Repair:** Attribute kernel checking specifically to the ten named Lean declarations. Identify the general non-dyadic extension and the \(3/50\) observation as paper-level consequences.
>
> ## 3. Nonblocking improvements
>
> ### Remaining I3 — Preserve the shadow prerequisite in the collision pilot
>
> **Location:** `docs/proof-plan.md:586`, Priority 2.
>
> The discriminating anchor and scale are correctly recorded. The later pilot should also retain the original review’s qualification that comparisons with further accelerated countermodels require justified shadow estimates for those models.
>
> This matters especially for the piecewise dipole pair, whose ordinary decaying tails do not automatically provide a growing-order backward-difference estimate.
>
> **Recommendation:** Add that qualification to the active Priority 2 contract. Exact lag-count execution can remain scheduled for the later investigation.
>
> ### New I6 — State the asymptotic quantifiers on the exceptional-set bound
>
> **Locations:** `docs/proof-plan.md:585` and `docs/m4-multishift-noncollapse.md`, §4.3.
>
> The corrected proportion bound is valid. Its exponential-decay conclusion requires a fixed positive word length \(w\) and sufficiently large anchors. When \(L<w\), the displayed product can exceed one.
>
> **Recommendation:** State explicitly that for every fixed \(w\ge1\), some \(c_w>0\) gives the claimed exponential bound for all sufficiently large \(r\). The empty word is trivial and requires no counting estimate.
>
> This is a small clarification of the intended asymptotic contract.
>
> ## 4. Open questions or missing evidence
>
> **No remaining acceptance-blocking questions beyond the confirmed defects.**
>
> - **Q1 resolved.** The investigation now identifies the intended cofinal desert-index hypothesis and retains the stronger alternatives. D3 and D7 concern factual details of that corrected scope.
> - **Q2 resolved with the stated evidence limitation.** The packet supplies the initial and updated diff identities and the relevant preservation receipts. Independent byte-level verification remains outside this inline review.
>
> ## 5. Coverage and limitations
>
> ### Prior-item disposition
>
> | ID | Status | Independent assessment |
> |---|---|---|
> | D1 | Resolved | Sufficient irrational bound distinguished from sharpness across non-dyadic real orbits. |
> | D2 | Resolved | Correct limits for \(x_L\) and \(m_L\), including the maximizing rotation. |
> | D3 | Partially resolved | Correct narrowing and active-index counterexample. Desert statement still includes zero. |
> | D4 | Resolved | Thickened-cylinder bound and exponential losses are correct. |
> | D5 | Resolved | Both checked separations have the correct interval and index restrictions. |
> | D6 | Resolved | Priority table uses `abs(...)` and preserves three-column structure. |
> | I1 | Implemented | Irrationality and all-shifts Thue–Morse proof are sound. |
> | I2 | Implemented, with new D8 | Odd cofactor and exact grid cardinality are correct. The growth justification needs repair. |
> | I3 | Partially implemented | Correct discriminating anchor recorded. Preserve the additional shadow prerequisite. |
> | I4 | Implemented | Nonempty zero and negative multipliers explicitly exercised. |
> | I5 | Implemented | Correct declaration name and pending-review blueprint status. |
> | Q1 | Resolved | Intended retirement is now identifiable. |
> | Q2 | Resolved with limitation | Supplied receipts retained as caller evidence. |
>
> ### Independent mathematical recheck
>
> **Lean contracts.** I inspected the three definitions, ten public theorem statements and proofs, root export, full-type applications, concrete boundary examples, and ten new guarded axiom audits. The fixed-vector quantification, signed scaling, inclusive prefix indexing, recurrence index \(n+1\), and two Wall-C differences agree with the stated contracts. No additional Lean or trust defect was found.
>
> **Thue–Morse proof.** The minimal eventual period argument works for both parities. The normalized even suffix is exactly the order-preserving substitution of the smaller-index normalized suffix. An odd suffix begins with \(001\) or \(010\), strictly below \(011\). Complementation correctly converts the leading hexadecimal \(F\) case to distance from the nearest integer. This establishes the claimed upper bound for every shift. The matching irrational infimum remains open.
>
> **Denominator and conditional grid.** The \(2\)-adic denominator argument works because each BBP coefficient has denominator valuation at most one at \(2\), and \(16^k\) clears that factor for \(k\ge1\). The unique terminal \(5^{2r}\) pole gives the stated valuation. Writing \(m=\operatorname{ord}_{D_N}(16)\), the conditional subgroup has cardinality
>
> \[
> \frac{\operatorname{lcm}(5^{a-1},m)}m
> =5^{\max(0,a-1-v_5(m))}.
> \]
>
> The principal-unit subgroup modulo \(5^a\), combined with the fixed CRT component, yields the required translated uniform grid. D8 affects the subsequent growth justification.
>
> **Boundary thickening.** There are at most
> \[
> 16^L(1-16^{-w})^{\lfloor L/w\rfloor}
> \]
> avoiding cylinders. Each enlarged circular interval has length at most \(16^{-L}+2b_N\) and contains at most \(G_N(16^{-L}+2b_N)+1\) grid points. Summing and dividing by \(G_N\) gives exactly the proposed bound. Both additional losses decay exponentially at the stated scales after D8’s correction. The even-\(k\) telescoping control correctly demonstrates why this enlargement is needed.
>
> **Strategy.** The scheduled portfolio reconciliation and separation of advisory and acceptance roles appear sound. The accelerated-shadow direction remains a justified investigation. The initialized numerator’s persistent exceptional-set exclusion and the proposed collision estimates remain unsupported mathematical obligations. The \(r=3\) pilot has the correct parameters \(N=1953,\ k=976,\ L=390,\ H=256\).
>
> ### Evidence scope
>
> I reviewed the supplied nine-file diff against baseline `abab035240db82c2dbfa8d22d7ee93783feedd9b`, identified by caller-supplied SHA-256 `e1e9cd280a7d1878588eca54ce70436e9433369d01c5169f2f31293d7feda4c4`.
>
> I applied all five guides supplied in full at their stated baseline revisions, including both adversarial review guides and the strategy-review provisions of `docs/meta-proof-plan.md`.
>
> I independently inspected the inline source, checker logic, mathematical derivations, prior findings, dispositions, and strategy records. I performed no shell operations, builds, probes, file changes, delegation, or network access. The successful Lean builds, 323 guarded audits, documentation validation, 39 tests, diff checks, checker execution, and hashes remain **caller-provided evidence**.
>
> **Acceptance disposition:** Five original defects resolved, one partially resolved, three new defects, one remaining improvement, one new improvement, and no outstanding evidence questions that independently block acceptance. A focused recheck of the mathematical and status corrections is required before acceptance.

**Caller dispositions on focused follow-up recheck 1 (`01a2ab4c-9dab-7b92-8520-1376eff3f3b7`):**

- **Remaining D3 ($n = 0$ endpoint excluded from desert-index denominator separation and $(1/6, 4/15)$ containment) — Implemented:** Explicitly separated $n = 0$ ($S_0^{(D)} = 1/5$, $S_0^{(D_{\mathrm{mir}} )} = 17/105 < 1/6 < 1/3$, sharing prime $5$ while avoiding $[1/3, 1)$) and restricted both common $(1/6, 4/15)$ containment and desert-index denominator separation ($\operatorname{den}(S_n^{(D)}) = 5$) to positive indices $n \ge 1$ across [m4-multishift-noncollapse.md](../m4-multishift-noncollapse.md#3-4-gate-boundary-analysis-thuemorse-irrational-threshold-and-decaying-dipole-mirror-pair), [proof-plan.md](../proof-plan.md), [m4-handoff.md](../m4-handoff.md), [research-log.md](../research-log.md), and `checker_v4.py` (SHA-256 `2970399045ecdc86dd242d0a774e8cabfe3ed81179b017d1f96579738c497209`).
- **New D7 (Actual BBP top-octave prime partition is $\{1, 5\}$ vs. $\{3, 7\} \pmod 8$) — Implemented:** Corrected the actual BBP top-octave $(4n + 3, 8n + 7]$ prime residue partition to $p \equiv 1, 5 \pmod 8$ dividing $\operatorname{den}(S_n^{(A)})$ versus $p \equiv 3, 7 \pmod 8$ dividing $\operatorname{den}(S_n^{(A - 4C)})$ across [m4-multishift-noncollapse.md](../m4-multishift-noncollapse.md), [proof-plan.md](../proof-plan.md), [m4-handoff.md](../m4-handoff.md), [research-log.md](../research-log.md), and the `D3` caller disposition note above (preserving all verbatim reviewer quotes unchanged), and added an explicit exact rational check verifying this $\{1, 5\}$ vs. $\{3, 7\} \pmod 8$ partition across $1 \le n \le 30$ in `checker_v4.py`.
- **New D8 (Bound underlying primes $p \mid D_N$ rather than prime powers $p^e \parallel D_N$) — Implemented:** Replaced the false prime-power bound in [m4-multishift-noncollapse.md](../m4-multishift-noncollapse.md#4-cycle-3-strategy-review-synthesis-accelerated-5-adic-initialized-shadows-paper-pilot-for-cycle-4) §4.2 with the exact prime bound ($p \le 8N + 7 = 5^{2r} + 6$, $p \notin \{2, 5\}$; explicitly recording and asserting the $r = 2$ counterexample $v_3(D_{78}) = 43$, $3^{43} > 631$ in `checker_v4.py`): because $\operatorname{ord}_{p^e}(16) \mid p^{e-1}(p - 1)$ with $p \neq 5$, $v_5(\operatorname{ord}_{p^e}(16)) \le v_5(p - 1)$ is independent of $e$, and since no odd prime $p \le 5^{2r} + 6$ satisfies $5^{2r} \mid (p - 1)$ ($p - 1$ even would force $p \ge 2 \cdot 5^{2r} + 1 > 5^{2r} + 6$ for $r \ge 1$), $v_5(\operatorname{ord}_{D_N}(16)) \le 2r - 1 \le \log_5(8N + 7)$ and therefore $G_N \ge 5^k$ unconditionally for every $r \ge 1$.
- **New D9 (Closing kernel-status attribution in `m4-multishift-noncollapse.md` §5) — Implemented:** Updated the closing scope paragraph of [m4-multishift-noncollapse.md](../m4-multishift-noncollapse.md#5-reproducible-exact-arithmetic-checker-and-receipt) so Lean kernel certification is attributed specifically to the ten named public declarations in `PiDisjunctivity/BBP/MultiShiftNonCollapse.lean`, while explicitly identifying the general non-dyadic real-orbit $1/17$ observation and the $\delta = 3/50$ irrational bound in §2.1 as paper-level consequences.
- **Remaining I3 (Preserve justified-shadow prerequisite before comparing accelerated windows on other countermodels) — Implemented:** Added the explicit qualification in [proof-plan.md](../proof-plan.md#current-m4-priorities) (Priority 2), [m4-multishift-noncollapse.md](../m4-multishift-noncollapse.md) §4.3, and [research-log.md](../research-log.md) that comparing accelerated-window lag-collision counts $E_N(H)$ against piecewise dipole or other countermodels requires first establishing a justified growing-order shadow estimate for each such model.
- **New I6 (Explicit asymptotic quantifiers $w \ge 1$ and sufficiently large $r$ on the $e^{-c_w N}$ bound) — Implemented:** Explicitly stated in [proof-plan.md](../proof-plan.md#current-m4-priorities) (Priority 1), [m4-multishift-noncollapse.md](../m4-multishift-noncollapse.md) §4.3, [m4-handoff.md](../m4-handoff.md), and [research-log.md](../research-log.md) that for every fixed positive word length $w \ge 1$, there exists $c_w > 0$ bounding $(1 + 2 \cdot 16^L b_N + 16^L / G_N)(1 - 16^{-w})^{\lfloor L/w \rfloor} \le e^{-c_w N}$ for all sufficiently large $r$ (noting $L < w$ can exceed $1$ and $w = 0$ is trivial).
#### Focused follow-up recheck 2 (`01a2ab56-ae9b-7950-9192-f58933565559`)

- **Reviewer identity & scope:** Fresh read-only `gpt-6.3-astra` session `01a2ab56-ae9b-7950-9192-f58933565559` (`46s`, `99,656` tokens, exit `0`; OpenAI meter `35% → 35%`, credit balance `31793.4978140000` unchanged). Inspected the 9-file updated staged diff `/tmp/pi-m4-cycle3-recheck2-20261225/diff.patch` (`165,999` bytes, SHA-256 `a5dbb741b6512efb6d408ceceaa46aef004aca5d88bd76cfbf9a31da6fef6418`, inline packet `/tmp/pi-m4-cycle3-recheck2-20261225/recheck2_packet.md`, `305,138` bytes, SHA-256 `9692d92f9d9f0680f96f590f4b94ca32dea7c12f58a1a2fd3b3f590885ecacb9`) against baseline `abab035240db82c2dbfa8d22d7ee93783feedd9b` with all 5 full guides at unchanged hashes.
- **Verbatim response (`/tmp/pi-m4-cycle3-recheck2-20261225/recheck2_response.md`, `3148` bytes, `ends_with_nl=False`, `has_cr=False`, byte-identical unquoted SHA-256 `9295903e906e7ea6440b5399b78e9ab955770e694b4271923d38bd552d333899`):**

> ## 1. Verdict
>
> **Accept the focused corrections.** All four outstanding defects (D3, D7, D8, D9) are resolved, and both improvements (I3, I6) are implemented. I found no new defect.
>
> The accelerated-shadow construction remains a sound paper-level reduction. Excluding persistent exceptional membership of the initialized numerator remains open. **V, Hπ, M4, and π disjunctivity remain open.**
>
> ## 2. Defects
>
> **None remaining or newly identified.**
>
> | ID | Status | Independent assessment |
> |---|---|---|
> | D3 | Resolved | §3.2 correctly separates zero, including the shared prime 5 and \(17/105<1/6\). Positive desert indices and the active \(n=40\) counterexample have the correct scope. |
> | D7 | Resolved | The unique top-octave poles give precisely \(\{1,5\}\) for \(A\) and \(\{3,7\}\) for \(A-4C\) modulo 8. |
> | D8 | Resolved | The underlying-prime bound and strengthened unconditional grid estimate are valid. |
> | D9 | Resolved | §5 correctly limits kernel certification to the ten named public theorems and identifies the additional threshold observations as paper-level mathematics. |
>
> **D8 independent derivation.** In `docs/m4-multishift-noncollapse.md` §4.2, every \(p^e\parallel D_N\) satisfies \(p\ne2,5\) and \(p\le5^{2r}+6\). Euler’s theorem gives
>
> \[
> v_5(\operatorname{ord}_{p^e}(16))
> \le v_5(p-1).
> \]
>
> If \(5^{2r}\mid p-1\), parity forces \(p\ge2\cdot5^{2r}+1>5^{2r}+6\) for every \(r\ge1\). Taking the least common multiple of the local orders therefore gives
>
> \[
> v_5(\operatorname{ord}_{D_N}(16))\le2r-1.
> \]
>
> Substitution into the exact grid formula yields
>
> \[
> G_N\ge5^{(2r+k)-1-(2r-1)}=5^k.
> \]
>
> The argument accommodates arbitrarily large prime-power divisors, including the reported \(3^{43}\mid D_{78}\).
>
> ## 3. Nonblocking improvements
>
> **None remaining or newly identified.**
>
> - **I3 implemented.** Priority 2, §4.3 and the research log preserve the model-specific shadow prerequisite.
> - **I6 implemented.** The fixed \(w\ge1\), sufficiently large \(r\) quantifiers are correct. Both boundary losses decay exponentially, and the avoidance factor contributes a strictly negative exponential rate for each fixed positive \(w\).
>
> ## 4. Open questions or missing evidence
>
> **None blocking acceptance of this focused recheck.** Q1 and Q2 retain their previously resolved dispositions and stated evidence limitations.
>
> ## 5. Coverage and limitations
>
> I inspected the supplied nine-file diff against baseline `abab035240db82c2dbfa8d22d7ee93783feedd9b`, identified by caller-supplied SHA-256 `a5dbb741b6512efb6d408ceceaa46aef004aca5d88bd76cfbf9a31da6fef6418`.
>
> I applied all five supplied guides at their stated revisions, including both adversarial guides. I independently assessed the mathematical derivations, checker logic, Lean declaration scope, prior dispositions and corresponding strategy records.
>
> I performed no tool calls, builds, probes, edits, delegation or network access. Execution results, hashes and live-index identity remain caller-provided evidence.
>
> **Review-cycle disposition:** Nine defects resolved, six improvements implemented, two questions resolved, zero remaining acceptance-blocking findings.

**Cycle 3 acceptance review summary.** Three complete acceptance-review passes (`01a2ab3d-51ac-7532-862c-6ff4f5506bde`, `01a2ab4c-9dab-7b92-8520-1376eff3f3b7`, `01a2ab56-ae9b-7950-9192-f58933565559`, separate from advisory Strategy Review `01a2ab2d-4598-7132-a631-c8a2e91a8359`). Nine defects (`D1–D9`) fixed (`0` remaining defects, `0` Lean defects across all three passes), six nonblocking improvements (`I1–I6`) implemented, two open questions (`Q1–Q2`) resolved (`0` acceptance-blocking questions remaining). Subsequent edits record this final review outcome only (updating the Blueprint row to `**Kernel checked and independently reviewed**` and recording the final review summary in `docs/research-log.md` and `docs/m4-handoff.md`). `V`, `Hπ`, M4 and `PiHexadecimalDisjunctivity` remain open.

## Research cycle 4 — 2026-12-25

### Initial changed-file acceptance review (`01a2ab7a-195b-7be2-bf66-5b887fd967eb`)

- **Reviewer identity & separation:** Fresh, uninvolved read-only `gpt-6.3-astra` session `01a2ab7a-195b-7be2-bf66-5b887fd967eb` (`codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --ephemeral -s read-only`, `2m44s`, `110,398` tokens, exit `0`; OpenAI meter `34% → 33%` on `afdb1338-33ae-4d64-b876-e4d7ed91ce1a` / `reset_at: 2026-12-27T00:55:01.000000Z`, credit balance `31793.4978140000` unchanged).
- **Reviewed baseline, scope & exact hashes:** Baseline `4fa7960d4e15fb7bc7e7d3a88594da1fe54958f6`; 9 task-owned paths (`PiDisjunctivity.lean`, `PiDisjunctivity/BBP/AcceleratedFiveAdicShadow.lean` [7 `@[expose]` definitions + 20 public theorems], `Test.lean`, `docs/agy-reports/m4-continuation-review.md`, `docs/m4-accelerated-5adic-shadows.md`, `docs/m4-handoff.md`, `docs/proof-blueprint.md`, `docs/proof-plan.md`, `docs/research-log.md`); `prepare_review.py` initial staged diff `/tmp/pi-m4-cycle4-review-20261225/diff.patch` (`152,678` bytes, SHA-256 `8c8fd8936ccbaa89f65ed3efe28790ae3cd63ad267063e15e0ce14f1642a95b7`); inline packet `/tmp/pi-m4-cycle4-review-20261225/full_packet.md` (`275,400` bytes, SHA-256 `1d19ec6e9bd06760ac07eab274ec28671965cf52ca7479b9196b4c7c1dc08e0e`).
- **Full guides supplied at baseline `4fa7960`:**
  - `AGENTS.md` (SHA-256 `196eaccb19baf890bd66b9c6ba9a440d7d61f58fbae9ea111b4f9066829fef77`)
  - `docs/gemini-review.md` (SHA-256 `aa856abbedc38d74427347cc2a78702632ddb287e3bd7a725c8b7919b4894b22`)
  - `docs/code-reviews/lean-adversarial-review-prompt.md` (SHA-256 `5e1ed89a9548069129a6ca36272679c7f608b255767dc656e92363937c89e289`)
  - `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` (SHA-256 `01bfcae91c73174f7a6b7c88aac7df8174e4283db5b7d8ae580fcd6963b7c251`)
- **Verbatim response capture (`/tmp/pi-m4-cycle4-review-20261225/review_response.md`, raw `12375` bytes, `ends_with_nl=False`, `has_cr=False`, raw SHA-256 `e10b2fc9d08b52fe8b413d1300e4e46815d6cdd74d670d58dd24697de6d3c727`; `6` trailing-double-space hard-break lines `[113, 116, 119, 122, 127, 130]` trimmed solely to satisfy `git diff --cached --check`, giving `12363` unquoted bytes with SHA-256 `244264496e965734b2c5c8c77f2945167ab0842322fb66d75634bec6f0ec6584`):**

> ## 1. Verdict
>
> **Changes requested before Cycle 4 acceptance.** The supplied Lean implementation supports the advertised exponential shadow, denominator valuation, complete-period grid, thickened-arc and collision-count theorems. I found no defect in those twenty theorem statements or their proof dependencies by inspection.
>
> The accompanying mathematical analysis contains an incorrect digit implication, an unsupported prime-survival criterion, and several finite-check and downstream-contract discrepancies. These affect acceptance of the combined research result. `V`, `Hπ`, M4 and `PiHexadecimalDisjunctivity` remain open.
>
> Reviewed baseline `4fa7960d4e15fb7bc7e7d3a88594da1fe54958f6`, supplied nine-path diff SHA-256 `8c8fd8936ccbaa89f65ed3efe28790ae3cd63ad267063e15e0ce14f1642a95b7`.
>
> ## 2. Defects
>
> ### D1 — High. The prime-survival test uses the wrong coefficient
>
> **Location** — `docs/m4-accelerated-5adic-shadows.md:82`, §5, with downstream implications for `docs/proof-plan.md:586` and the Cycle 4 research-log decision.
>
> The coefficient multiplying the pole at index \(m_p\) is
>
> \[
> F_t=\sum_{j=0}^{\min(k,t)}(-1)^j\binom{k}{j}16^{t-j},
> \qquad t=N-m_p.
> \]
>
> The stated condition \(p\nmid\binom{k}{t}\) does not establish \(p\nmid F_t\).
>
> For example, at the actual anchor \(N=78\), take admissible \(k=16\), \(m_p=77\), and prime \(p=617=8m_p+1\). This prime lies in the specified top octave. Here \(F_1=16-k=0\), although \(617\nmid\binom{16}{1}\). The pole disappears completely.
>
> This example refutes the general coefficient inference. It does not independently refute a specialized survival theorem restricted to \(k=\lfloor N/2\rfloor\) at the designated anchors.
>
> **Repair** — Replace the survival condition with \(p\nmid F_{N-m_p}\), explain uniqueness of the top-octave denominator occurrence, and record establishing sufficiently many such surviving poles as an open Cycle 5 subproblem. The binomial condition alone is especially uninformative here because the relevant primes exceed \(k\).
>
> ### D2 — High. The even-order inequality does not imply a leading hexadecimal `F`
>
> **Location** — `docs/m4-accelerated-5adic-shadows.md:46`, §3.1.
>
> The theorem establishes \(R^*_{N,k}<16^{N+1}\). The prose infers a leading digit `F` for every even \(k\le N\).
>
> Take \(N=k=0\). Then
>
> \[
> R^*_{0,0}=16-\frac19,\qquad
> \left\lfloor16\operatorname{fract}(R^*_{0,0})\right\rfloor=14.
> \]
>
> The claimed universal digit conclusion is false. The checked inequality and the specific \(r=3\) digit assertion survive.
>
> **Repair** — Restrict the digit statement to the individually verified example or supply a separate proximity argument for the intended half-order anchors. The displayed integral in the Lean proof gives, when \(2k\le N\),
>
> \[
> 0<16^{N+1}-R^*_{N,k}
> \le \frac19(4/15)^k
> \]
>
> for even \(k\). This is below \(1/16\) for \(k\ge1\). This paper repair follows directly from the integral estimate and has not been tested in Lean.
>
> ### D3 — High. Gate 3 uses a different window and misstates the lag complexity
>
> **Location** — `docs/m4-accelerated-5adic-shadows.md:66–73,391–407`, checker `tm_pts`.
>
> The table specifies the window \([1953,2343)\), whereas `tm_bit(t + m)` evaluates starts \(0,\ldots,389\).
>
> The reported total can nevertheless be recovered mathematically for the intended window. Writing \(C(n)\) for the number of Thue–Morse bit transitions among the first \(n\) adjacent pairs gives \(C(n)=n-C(\lfloor n/2\rfloor)\). Consequently,
>
> \[
> C(2343)-C(1953)=1562-1302=260.
> \]
>
> The four two-digit cells have multiplicities \(65,130,130,65\). Distinct cells cannot produce additional near-collisions, including across the circle seam, because `000` and `FFF` are absent. Thus the intended total is indeed
>
> \[
> 2\binom{65}{2}+2\binom{130}{2}=20930.
> \]
>
> The table's “quadratic across dyadic lags” wording is also untenable. Each lag contributes at most \(L-h\), and all dyadic lags together contribute at most \(O(L\log L)\).
>
> **Repair** — Use `tm_bit(1953 + t + m)`, rerun the checker, and replace the lag characterization with a measured maximum or a correct statement about total collisions. Refresh the embedded source, receipt and hashes.
>
> ### D4 — Medium. The dipole error assertion omits the enclosure margin
>
> **Location** — `docs/m4-accelerated-5adic-shadows.md:73,409–434`, checker `err_D_21`.
>
> The assertion compares the naive shadow with the truncated dipole constant. It establishes a distance exceeding \(1/9\) for that approximation. The true distance is certified only above \(1/9-\texttt{tail_D_err}\) from the displayed assertion.
>
> The weaker conclusion exceeding \(1/17\) survives comfortably. The collision and cell classifications already include appropriate margins.
>
> **Repair** — Assert `err_D_21 > Fraction(1, 9) + tail_D_err` and rerun, or weaken the recorded bound to the certified value. The stronger assertion is untested.
>
> ### D5 — High. The proposed sufficiency criterion lacks its essential exponent quantifier
>
> **Location** — `docs/m4-accelerated-5adic-shadows.md:77–82`, §5, and `docs/proof-plan.md:586`.
>
> A bound \(E_N(H)\le L^{1+\varepsilon}\) with an unspecified fixed positive \(\varepsilon\) does not deliver the proposed maximal-complexity argument. Cauchy–Schwarz then yields only approximately \(L^{1-\varepsilon}\) occupied cells. The entropy loss from avoiding a fixed word can be arbitrarily small as the word length increases.
>
> **Repair** — State the sufficient target explicitly as
>
> \[
> \forall\varepsilon>0,\ \forall r_0,\ \exists r\ge r_0,\quad
> E_{N_r}(H_r)\le L_r^{1+\varepsilon}.
> \]
>
> Explain the paper reduction. If visitation fails, choose a fixed cylinder strictly inside an eventually avoided interval. Exponential shadow accuracy forces the corresponding length-\(\log_{16}H\) shadow blocks to avoid that word, apart from any discarded terminal starts. Their occupied-cell count is then \(O(H^{1-\delta_w})\) for some \(\delta_w>0\), contradicting the collision lower bound when \(\varepsilon<\delta_w\).
>
> A generic power saving over quadratic collisions remains a useful intermediate experiment. Its sufficiency for `V` is unestablished without the stronger exponent control.
>
> ### D6 — Medium. The checker receipt overstates grid verification
>
> **Location** — `docs/m4-accelerated-5adic-shadows.md:91`, §6 checker `grid_exps` loop and final `print`.
>
> The printed receipt associates the grid exponents with both `A & A_*`. The order calculation exclusively uses `shadows_A[r].denominator`. The assertions for `A_*` cover the denominator valuation and coprimality.
>
> **Repair** — Label the grid exponents as BBP-only in the receipt, or calculate the control orders separately. Preserve the distinction when updating the frozen evidence.
>
> ## 3. Nonblocking improvements
>
> **I1 — Make the control's shared grid explicit.**
> `docs/m4-accelerated-5adic-shadows.md:43–52`, `docs/proof-plan.md:585`. Shared valuation alone does not establish shared grid size. The control denominators have prime factors at most \(8N+9=5^{2r}+8\), together with factors of \(15\). The same parity argument excludes \(5^{2r}\mid p-1\). Adding this short paper argument would directly substantiate the decision to suspend grid amplification. Low cost, current scope.
>
> **I2 — Exercise the advertised boundary contracts directly.**
> `Test.lean:4980–5015`, `AcceleratedFiveAdicShadowAudit`. The concrete collision examples evaluate `strictCollisionCount`, while the general theorem is exercised by the signature audit. The comments also mention even \(k=0\), but the concrete strict-inequality application uses \(k=2\). Add direct theorem applications at \(L=0,4\), even \(k=0\), and a wrapped grid count. This would discriminate contract regressions from definition evaluation. Suggested checks are unrun.
>
> **I3 — Strengthen per-lag evidence cheaply.**
> `docs/m4-accelerated-5adic-shadows.md:68–73`, checker `rational_collision_count`. Preserve and assert the returned maximum for `F`, and check that its colliding pairs are precisely those with \(3\mid h\). The current aggregate count and occupied-cell count do not establish their lag placement. This is a small extension to an existing computation.
>
> **I4 — Distinguish ordinary cell equality from proximity to the collision threshold.**
> `docs/m4-accelerated-5adic-shadows.md:61–68`. The 390 wall-margin checks certify the true π cells. They do not certify that the true π orbit has exactly 608 near-collisions. The present shadow functional is mathematically appropriate. If an exact π collision count is desired, assert that every shadow pair's circular distance differs from \(1/256\) by more than twice the maximum window error. Otherwise retain explicit shadow labeling. Optional, current scope.
>
> ## 4. Open questions or missing evidence
>
> **Q1 — Corrected finite-check receipt.**
> `docs/m4-accelerated-5adic-shadows.md`, §§4 and 6. The smallest caller check is one execution of the corrected checker addressing D3, D4 and D6, with the exact revised source, output and hashes. Acceptance of the currently stated finite verification depends on that evidence.
>
> **Q2 — Specialized top-octave survival.**
> `docs/m4-accelerated-5adic-shadows.md:82`. Is there independent evidence for the claimed survival implication restricted to half-order 5-adic anchors? A modular evaluation of the actual \(F_t\) for the eligible primes at \(r=2,3\) would provide a useful initial falsification test. Passing these cases would leave the general theorem open. Acceptance can proceed without such a theorem once D1 is corrected and the obligation is explicitly retained.
>
> ## 5. Coverage and limitations
>
> ### Mathematical and strategic coverage
>
> | Obligation | Independent assessment |
> |---|---|
> | Exact integral and initialized shadow | Correct indexing, normalization, sign and exponent bounds in the supplied Lean source. |
> | Valuation and complete-period grid | Correct unique minimal valuation argument, cofactor bound, principal-unit construction and period reduction. No hidden Euler-cover requirement found. |
> | Telescoping control | Checked valuation and strict even-order inequality support the stated Lean contracts. D2 affects the stronger prose conclusion. |
> | Thickened arcs and avoidance | Single-arc transfer and strict grid estimate are sound. The summed exceptional-set estimate is a valid paper corollary for sufficiently large anchors. |
> | Collision interface | The strict-pair definition and fiber-count identity are correct. The checker uses the correct circular-distance threshold and pair ranges. |
> | Initialized numerator dispersion | Open. D1 and D5 affect the proposed next research step. |
>
> The exact subgroup-size formula is consistent with taking the kernel of reduction from the generated subgroup modulo \(Q\) to its image modulo \(D\), using the order modulo \(5^{2r+k}\). The paper asymptotic estimates also have the required exponential decay.
>
> I support suspension of further grid amplification, subject to the clarification in I1. I support a bounded Priority 2 investigation with D1 and D5 corrected. The finite separation supplies a useful diagnostic. It supplies no cofinal collision estimate.
>
> ### Verification record
>
> I applied the supplied full versions of `AGENTS.md`, `docs/gemini-review.md`, `docs/code-reviews/lean-adversarial-review-prompt.md`, and `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` at the specified baseline and guide hashes.
>
> I inspected all nine supplied diff sections, the surrounding source excerpts, the checker and its receipt. I independently reconstructed the analytic, arithmetic and combinatorial arguments, including the separating examples and Thue–Morse count above. I found seven exposed definitions, twenty public theorem declarations, corresponding signature applications and twenty new guarded axiom audits. No prohibited proof bypass or external Lean dependency is visible in the supplied changes.
>
> The successful builds, axiom outputs, repository-wide counts, documentation checks, unit tests, checker execution and artifact hashes are caller receipts. I did not independently execute commands, inspect the checkout, recompute hashes, verify usage authorization, modify files or contact services.
>
> **Acceptance remains pending resolution of D1–D6 and Q1, followed by focused review of the substantive corrections.**

**Caller dispositions on initial Cycle 4 review (`01a2ab7a-195b-7be2-bf66-5b887fd967eb`):**

- **D1 (Top-octave prime pole survival criterion uses $p \nmid F_{N - m_p}$ rather than $p \nmid \binom{k}{N - m_p}$) — Implemented:** Replaced $p \nmid \binom{k}{N - m_p}$ with $p \nmid F_{N - m_p}$ ($F_t = \sum_{j=0}^{\min(k,t)} (-1)^j \binom{k}{j} 16^{t-j} = [x^t]\frac{(1-x)^k}{1-16x}$) in [m4-accelerated-5adic-shadows.md](../m4-accelerated-5adic-shadows.md#5-exact-downstream-mathematical-obligation-for-cycles-5), [proof-plan.md](../proof-plan.md#current-m4-priorities), [m4-handoff.md](../m4-handoff.md), and [research-log.md](../research-log.md); explained uniqueness of the top-octave occurrence $p = 8 m_p + r_p$ ($r_p \in \{1, 5\}$, $2p > 8N + 5$, $p$ coprime to $30$ and unable to divide $8m + 4$ or $8m + 6$), asserted the $(N = 78, k = 16, p = 617, F_1 = 0)$ counterexample in `checker_v2.py`, and explicitly recorded proving cofinal positive-density pole survival $p \nmid F_{N - m_p}$ as an open Cycle 5 subproblem.
- **D2 (Even-order inequality $R^*_{N,k} < 16^{N+1}$ vs. leading hexadecimal digit `F`) — Implemented:** Updated [m4-accelerated-5adic-shadows.md](../m4-accelerated-5adic-shadows.md#3-telescoping-negative-control-a_n-and-boundary-thickened-circle-arc-counts-lean-parts-4--6) (§3.1 and §6 scope attribution), [proof-plan.md](../proof-plan.md#current-m4-priorities), [proof-blueprint.md](../proof-blueprint.md), [m4-handoff.md](../m4-handoff.md), and [research-log.md](../research-log.md) to separate the Lean theorem `teleStarShadow_lt_pow_of_even` ($R^*_{N,k} < 16^{N+1}$ for all even $k \le N$, noting $R^*_{0,0} = 16 - 1/9$ has leading digit `E = 14`, verified in `checker_v2.py`) from the paper integral proximity bound $0 < 16^{N+1} - R^*_{N,k} \le \frac{1}{9}(4/15)^k < 1/16$ for even $k \ge 2$ with $2k \le N$ (which holds for $k = \lfloor N/2 \rfloor$ at every even-$k$ anchor and is verified directly at $r = 3$, $N = 1953, k = 976$, digit `F = 15`, in `checker_v2.py`).
- **D3 (Gate 3 Thue–Morse window offset $[1953, 2343)$ and lag characterization) — Implemented:** Updated `checker_v2.py` (`tm_bit(1953 + t + m)`) and [m4-accelerated-5adic-shadows.md](../m4-accelerated-5adic-shadows.md#4-cauchyschwarz-collision-interface-lean-part-5--discriminating-r--3-4-gate-diagnostic) (§4.2 and §6) to evaluate Gate 3 on the exact window $[1953, 2343)$ (confirming $E(256) = 20{,}930$ and occupied cells `{0, 15, 240, 255}`), replaced `"quadratic across dyadic lags"` with the exact measured maximum single-lag count `231` (`h = 24`), and added the analytical explanation ($C(2343) - C(1953) = 260$, cell multiplicities $65, 130, 130, 65$, $O(L \log L)$ total across dyadic lags vs. quadratic total across all lags).
- **D4 (Dipole $t = 21$ error assertion includes `tail_D_err` enclosure margin) — Implemented:** Strengthened the `checker_v2.py` assertion to `assert err_D_21 > Fraction(1, 9) + tail_D_err` (passing with exact rational arithmetic) so the true Gate-4 orbit distance from naive $R_{1953,976}^{(D)}$ at $t = 21$ ($n = 1974$) is certified strictly $> 1/9 > 1/17$.
- **D5 (Essential $\forall \varepsilon > 0$ exponent quantifier on $E_N(H)$ for sufficiency toward `V`) — Implemented:** Updated [m4-accelerated-5adic-shadows.md](../m4-accelerated-5adic-shadows.md#5-exact-downstream-mathematical-obligation-for-cycles-5) (§5) and [proof-plan.md](../proof-plan.md#current-m4-priorities) (Priority 2) to state the sufficient target explicitly as $\forall \varepsilon > 0,\ \forall r_0 \in \mathbb{N},\ \exists r \ge r_0,\ E_{N_r}(H_r) \le L_r^{1+\varepsilon}$ ($H_r = 16^{\lfloor \log_{16} L_r \rfloor}$), spelled out the paper reduction from an avoided open interval via an interior length-$w$ cylinder ($O_w(H_r^{1-\delta_w})$ occupied cells vs. Cauchy–Schwarz $\gg H_r^{1-\varepsilon}$ for $\varepsilon < \delta_w$), and distinguished this $\forall \varepsilon > 0$ criterion from fixed power-saving intermediate milestones $L_r^{2-\kappa}$.
- **D6 (Separate grid-exponent verification for $A$ and $A_*$ in checker and receipt) — Implemented:** Updated `checker_v2.py` to compute exact complete-period 5-adic grid exponents separately for both `shadows_A[r]` and `shadows_star[r]` at $r \in \{1, 2\}$ and report both (`G_A={1: 1, 2: 40}, G_star={1: 1, 2: 40}`) in `receipt_v2.txt`.
- **I1 (Explicit paper proof of shared unconditional $G_{N,k}^* \ge 5^k$ grid on $A_*(n)$) — Implemented:** Added the paper proof in [m4-accelerated-5adic-shadows.md](../m4-accelerated-5adic-shadows.md#3-telescoping-negative-control-a_n-and-boundary-thickened-circle-arc-counts-lean-parts-4--6) (§3.1) and [proof-plan.md](../proof-plan.md#current-m4-priorities) (Priority 1): every prime $p \mid D_{N,k}^*$ satisfies $p = 3$ or odd $p \le 8N + 9 = 5^{2r} + 8 < 2 \cdot 5^{2r} + 1$ ($r \ge 1$), so parity excludes $5^{2r} \mid (p - 1)$ and proves $G_{N,k}^* \ge 5^k$, substantiating suspension of further grid-size amplification.
- **I2 (Direct theorem applications at boundary parameters in `Test.lean`) — Implemented:** Updated `AcceleratedFiveAdicShadowAudit` in [Test.lean](../../Test.lean) to invoke `teleStarShadow_lt_pow_of_even 0 0` (even $k = 0$), `sq_le_card_image_mul_add_two_mul_strictCollisionCount` directly at $L = 0$ and $L = 4$, and `shiftedGrid_circleThickenedIco_count_lt` directly on the wrapped interval `circleThickenedIco 0 (1/8) (1/16)` (`u - b = -1/16 < 0`, `m = 8`).
- **I3 (Assert `max_lag` and exact `3 ∣ h` pair characterization for `F` in checker) — Implemented:** Updated `rational_collision_count` and `main` in `checker_v2.py` to assert `(EF, occF, lagF) == (25155, 3, (387, 3))` and verify across all $75{,}855$ pairs $(i, i + h)$ that $R_{1953,976}^{(F)}$ collides at threshold $1/256$ if and only if $3 \mid h$.
- **I4 (Distinguish $390/390$ cell-wall certification from $75{,}855$-pair collision-threshold certification) — Implemented:** Added the explicit $75{,}855$-pair threshold check $|\|16^j R_{1953,976}^{(A)} - 16^i R_{1953,976}^{(A)}\| - 1/256| > 2 \cdot 16^{390} (4/15)^{977}$ to `checker_v2.py` (passing across all pairs) and separated cell-wall certification from pair-threshold certification ($E_\pi(256) = E_{1953}(256) = 608$) in [m4-accelerated-5adic-shadows.md](../m4-accelerated-5adic-shadows.md#4-cauchyschwarz-collision-interface-lean-part-5--discriminating-r--3-4-gate-diagnostic) (§4.2).
- **Q1 (Corrected finite-check receipt) — Resolved:** Executed `/tmp/pi-m4-cycle4-5adic-20261225/checker_v2.py` (SHA-256 `2508bbc25f8b017e29145a1d27b976b84b798a5cc29fdfe4d7830942336468c3`, exit `0`) producing `/tmp/pi-m4-cycle4-5adic-20261225/receipt_v2.txt` (SHA-256 `6b5f97924e909b8ebf73b853ada7059d96bbb71ea0748d17a9f45347fbef5ed3`) and embedded both verbatim in [m4-accelerated-5adic-shadows.md](../m4-accelerated-5adic-shadows.md#6-reproducible-exact-arithmetic-checker-and-receipt) (§6).
- **Q2 (Modular evaluation of $F_{N - m_p} \bmod p$ at half-order 5-adic anchors $r = 2, 3$) — Resolved (with general cofinal survival retained open):** Added exact modular evaluation across all top-octave primes $p \in (4N + 3, 8N + 5]$ with $p \equiv 1, 5 \pmod 8$ in `checker_v2.py`, verifying $p \mid \operatorname{den}(R_{N,k}) \iff F_{N - m_p} \not\equiv 0 \pmod p$ and finding `24/24` (`100%`) survival at $r = 2$ ($N = 78, k = 39$) and `414/414` (`100%`) survival at $r = 3$ ($N = 1953, k = 976$), while explicitly keeping general cofinal pole survival open for Cycle 5.

### Focused follow-up recheck (`01a2ab89-8ac0-7e70-9d0f-2833bd0976c6`)

- **Reviewer identity & scope:** Fresh, uninvolved read-only `gpt-6.3-astra` session `01a2ab89-8ac0-7e70-9d0f-2833bd0976c6` (`codex exec -m gpt-6.3-astra --disable code_mode_host --web-search disabled --ephemeral -s read-only`, `2m49s`, `123,163` tokens, exit `0`; OpenAI meter `33% → 33%` on `afdb1338-33ae-4d64-b876-e4d7ed91ce1a` / `reset_at: 2026-12-27T00:55:01.000000Z`, credit balance `31793.4978140000` unchanged). Inspected the 9-file updated staged diff `/tmp/pi-m4-cycle4-recheck-20261225/diff.patch` (`187,564` bytes, SHA-256 `168bde75e71dd658d2e32b3f267582942b775e87679f1cbb6520cdf48f3ffe31`; inline packet `/tmp/pi-m4-cycle4-recheck-20261225/recheck_packet.md`, `325,172` bytes, SHA-256 `29678a9cd907dd1c3c45a5fd6783d6007bff87c55d9231f8b13286a62cf6beb2`) against baseline `4fa7960d4e15fb7bc7e7d3a88594da1fe54958f6` with all 4 full guides at unchanged hashes.
- **Verbatim response (`/tmp/pi-m4-cycle4-recheck-20261225/recheck_response.md`, `9173` bytes, `ends_with_nl=False`, `has_cr=False`, byte-identical unquoted SHA-256 `9909aa935aff1d5104b816bc877ef5da8d6350524211f8661ce9a391141b67a1`):**

> ## 1. Verdict
>
> **Accept the Cycle 4 mathematical and Lean results.** All six prior defects are resolved, all four improvements are implemented, and both evidence questions are resolved within their stated scope. I found no remaining acceptance-blocking defect.
>
> The strengthened collision criterion is a valid paper-level sufficient condition for `V`. However, I found a further obstruction to the proposed Cycle 5 strategy. The null control `4C` shares the entire specified top-octave prime-survival pattern with BBP at every anchor. This rules out survival alone as a distinguishing mechanism.
>
> Reviewed baseline `4fa7960d4e15fb7bc7e7d3a88594da1fe54958f6`, supplied nine-file staged diff SHA-256 `168bde75e71dd658d2e32b3f267582942b775e87679f1cbb6520cdf48f3ffe31`.
>
> `V`, `Hπ`, M4 and `PiHexadecimalDisjunctivity` remain open.
>
> ## 2. Defects
>
> ### Resolved
>
> | ID | Location | Independent assessment |
> |---|---|---|
> | D1 | `docs/m4-accelerated-5adic-shadows.md` §5 | The corrected coefficient \(F_{N-m_p}\) follows by interchanging the finite sums. The uniqueness argument excludes every other denominator occurrence, and the normalization is a \(p\)-adic unit. The \(617\) counterexample is correctly retained. |
> | D2 | §3.1 and §6 | The Lean inequality and paper digit conclusion are correctly distinguished. Factoring out \(x^{8(N-2k+1)}\) gives the claimed \(1/9\) integral factor when \(2k\le N\). The zero-order counterexample is correct. |
> | D3 | §4.2 and `checker_v2.py`, `tm_pts` | The corrected offset covers exactly \([1953,2343)\). The transition recurrence gives \(1562-1302=260\), yielding the four multiplicities and \(20,930\) collisions. The revised dyadic-lag characterization is correct. |
> | D4 | §4.2 and `err_D_21` | The strengthened assertion includes the enclosure margin. The reverse triangle inequality now certifies true-orbit distance strictly greater than \(1/9\). |
> | D5 | §5 and `docs/proof-plan.md:586` | The required quantifier order is restored. Since \(H\le L<16H\), the collision bound yields \(\gg H^{1-\varepsilon}\) occupied cells, contradicting the forbidden-word upper bound for \(\varepsilon<\delta_w\). |
> | D6 | §2.2, §6 and `exact_5adic_grid_exponent` | The checker independently factors and computes the orders for both denominators. The receipt distinguishes the two resulting exponent dictionaries correctly. |
>
> ### Remaining defects
>
> None.
>
> ### New defects
>
> None affecting the Cycle 4 acceptance claims. The strategic obstruction below concerns the proposed investigation, which the patch explicitly leaves open.
>
> ## 3. Nonblocking improvements
>
> ### Implemented
>
> - **I1 — Shared control grid.** The paper proof in §3.1 correctly bounds every cofactor prime and uses parity to exclude \(5^{2r}\mid p-1\). This supports suspending grid-size amplification.
> - **I2 — Boundary contracts.** `Test.lean`, `AcceleratedFiveAdicShadowAudit`, directly applies the requested theorems at even \(k=0\), \(L=0,4\), and the wrapped eight-point grid. The wrapped interval has length \(1/4\), satisfying the theorem's length hypothesis.
> - **I3 — Gate 2 lag evidence.** The checker tests the equivalence for every pair and asserts the maximum. Independently, the three residue classes each contain 130 indices, giving \(3\binom{130}{2}=25,155\) and maximum \(390-3=387\).
> - **I4 — Separate collision margins.** Both margin checks are correctly normalized. Circular distance changes by at most twice the uniform pointwise error, establishing the asserted transfer of all 75,855 classifications.
>
> ### Remaining prior improvements
>
> None.
>
> ### New improvements
>
> **I5 — High strategic value. Retire top-octave survival alone as a discriminator.**
>
> Location — `docs/m4-accelerated-5adic-shadows.md` §5, `docs/proof-plan.md:586`, and the Cycle 5 research-log decision.
>
> From the supplied checker definitions,
>
> \[
> A(m)-4C(m)=
> \frac4{8m+2}+\frac2{8m+3}+\frac2{8m+4}
> -\frac1{2(8m+7)}.
> \]
>
> For every eligible prime \(p\equiv1,5\pmod8\) in the specified octave, none of these denominators is divisible by \(p\). The even denominators have smaller odd factors, and the remaining odd denominators belong to the complementary residue classes. Also \(2p>8N+7\).
>
> Consequently,
>
> \[
> R^{(A)}_{N,k}-R^{(4C)}_{N,k}\in\mathbb Z_{(p)}.
> \]
>
> The two shadows therefore have identical pole survival and identical leading pole residues at **every** eligible prime, for every \(k\le N\).
>
> The null control also has the required exponential shadow estimate. Its polynomial kernel has absolute value at most \(33/2\) on \([0,1]\). Applying the same backward-difference integral argument to its zero sum gives
>
> \[
> |R^{(4C)}_{N,k}|
> \le \frac{11}{10}(4/15)^k
> \qquad (2k\le N+1).
> \]
>
> At half-order anchors, \(16^L|R^{(4C)}_{N,k}|=o(1/H)\). Thus every pair eventually collides, giving \(E^{(4C)}_N(H)=\binom L2\).
>
> **Recommendation for Cycle 5:** Record this obstruction before investing in a general survival theorem. Require a candidate to exploit additional information distinguishing BBP from `4C`, such as complementary residue-class contributions tied to a real-phase estimate. Cofinal survival remains an open arithmetic question, but even proving it would transfer the same survival property to the null control.
>
> This is a paper argument derived independently from the supplied definitions. It has not been formalized or executed.
>
> **I6 — Make the recurrence-to-orbit transfer explicit.**
>
> Location — `docs/m4-accelerated-5adic-shadows.md` §5.
>
> The displayed sufficiency argument is sound. Its exposition would be stronger with the explicit estimate
>
> \[
> d_{\mathbb R/\mathbb Z}
> \left(y_{n+1},\operatorname{fract}(16^{t+s}R_{N,k})\right)
> \le |\mathrm{bbpTail}(n)|+16^{t+s}b_{N,k},
> \quad n=N+t+s.
> \]
>
> Both terms tend uniformly to zero over the required offsets. This directly connects failure of the recurrence formulation of `V` to avoidance by the shadow blocks.
>
> **I7 — Tighten frozen-checker wording and regression assertions.**
>
> Location — §6, `checker_v2.py` docstring and `main`.
>
> The dipole docstring attributes the \(1/9+\texttt{tail_D_err}\) margin to the true orbit. The assertion establishes that stronger inequality for the truncated approximation and \(>1/9\) for the true orbit. The table and receipt correctly state the certified conclusion.
>
> For future reproducibility, also consider asserting the observed `grid_exps_star` dictionary, `lag_tm`, `lag_D`, and `top_octave_survival` values exactly. They are currently computed and printed, with weaker or aggregate assertions. These proposals are unrun.
>
> ## 4. Open questions or missing evidence
>
> - **Q1 — Resolved.** The corrected checker source, output, hashes and successful caller execution receipt are supplied and embedded in §6. The relevant repairs are visible in both supplied source copies.
> - **Q2 — Resolved at the requested finite scope.** The checker evaluates the actual \(F_t\bmod p\), enumerates the correct prime interval and residue classes, and cross-checks reduced-denominator divisibility. The reported \(24/24\) and \(414/414\) outcomes address the requested falsification test. General cofinal positive-density survival remains open.
>
> **New acceptance-blocking questions:** None.
>
> The substantive mathematical uncertainty remains whether BBP-specific arithmetic information beyond the shared pole data can establish the required cofinal collision bound.
>
> ## 5. Coverage and limitations
>
> I applied all four supplied guides in full at baseline `4fa7960`, using the specified revisions.
>
> | Guide | Supplied SHA-256 prefix | Application |
> |---|---|---|
> | `AGENTS.md` | `196eaccb19ba` | Trust, scope, status and acceptance requirements |
> | `docs/gemini-review.md` | `aa856abbedc3` | Independent review and finding dispositions |
> | `docs/code-reviews/lean-adversarial-review-prompt.md` | `5e1ed89a9548` | Theorem meaning, dependencies, boundaries and mathematical arguments |
> | `docs/code-reviews/lean-proof-strategy-and-tooling-review.md` | `01bfcae91c73` | Downstream sufficiency, countermodels and research investment |
>
> I inspected all nine supplied diff sections, the surrounding Lean excerpts, prior response, updated checker and receipt. I independently reconstructed the principal analytic, arithmetic and combinatorial implications, including the additional `4C` obstruction. The supplied Lean changes contain seven exposed definitions, twenty public theorems, corresponding signature applications and twenty guarded axiom audits. I found no prohibited proof bypass, unauthorized dependency, or consequential formatting defect by inspection.
>
> The builds, kernel execution, repository-wide axiom count, documentation checks, unit tests, checker execution, artifact hashes and usage telemetry remain caller-supplied evidence. I did not execute commands, inspect the checkout, recompute hashes, modify files, delegate or contact services.
>
> **Review-cycle disposition:** Six defects resolved, zero remaining defects, four prior improvements implemented, three new nonblocking improvements, two prior evidence questions resolved, and zero acceptance-blocking questions remaining. Cycle 4 is suitable for acceptance within its stated mathematical scope.

**Caller dispositions on focused follow-up recheck (`01a2ab89-8ac0-7e70-9d0f-2833bd0976c6`):**

- **I5 (Retire `(1, 5) mod 8` top-octave pole survival alone as a discriminator because $R_{N,k}^{(A)} - R_{N,k}^{(4C)} \in \mathbb{Z}_{(p)}$ while $|R_{N,k}^{(4C)}| \le \frac{11}{10}(4/15)^k$ gives $E_N^{(4C)}(H) = \binom{L}{2}$) — Deferred to Research Cycle 5 (next cycle, pointer recorded in [m4-handoff.md](../m4-handoff.md) and [research-log.md](../research-log.md)):** Independently confirmed by Carbon's preliminary `/tmp` test during the recheck (`835/835` surviving top-octave primes and `389/389` non-integral lags $16^i(16^h-1)R_{1953,976}^{(4C)} \notin \mathbb{Z}$ coexisting with `100%` collisions on `4 C`, plus sporadic half-order cancellation $F_{16}(1) = 0$ at $N = 33, k = 16, p = 257$). Deferred from the Cycle 4 commit solely to keep `docs/m4-accelerated-5adic-shadows.md` and `docs/proof-plan.md` byte-identical to the accepted rechecked patch `168bde75...`; triggered immediately at the start of **Research Cycle 5**, which formalizes both the `4C`/control top-octave non-separation barrier and the collision-to-`V` reduction in Lean 4 before testing genuinely discriminating real-phase/complementary-class mechanisms.
- **I6 (Explicit recurrence-to-orbit circular distance transfer $d_{\mathbb{R}/\mathbb{Z}}(y_{n+1}, \operatorname{fract}(16^{t+s} R_{N,k})) \le |\mathrm{bbpTail}(n)| + 16^{t+s} b_{N,k}$) — Deferred to Research Cycle 5 (pointer recorded in [m4-handoff.md](../m4-handoff.md) and [research-log.md](../research-log.md)):** Triggered immediately in **Research Cycle 5**, where the complete quantitative and asymptotic collision-complexity-to-`V` sufficiency theorem (including explicit `bbpTail n` + `16^(t+s) b_{N,k}` interior transfer to `bbpRecurrence (n + 1) ∈ Set.Ioo a b`) is formalized and kernel-checked in Lean 4.
- **I7 (Exact dictionary/tuple regression assertions in checker and dipole docstring wording) — Deferred to Research Cycle 5 (pointer recorded in [m4-handoff.md](../m4-handoff.md)):** Deferred from the Cycle 4 commit so the accepted frozen `checker_v2.py` (`2508bbc2...`) and `receipt_v2.txt` (`6b5f9792...`) in `docs/m4-accelerated-5adic-shadows.md` remain untouched; triggered on the Cycle 5 exact rational checker (which asserts exact tuple/dictionary values on all diagnostics).

**Cycle 4 acceptance review summary.** Two complete independent acceptance-review passes (`01a2ab7a-195b-7be2-bf66-5b887fd967eb`, `01a2ab89-8ac0-7e70-9d0f-2833bd0976c6`). Six defects (`D1–D6`) fixed (`0` remaining defects, `0` Lean defects across both passes), four prior nonblocking improvements (`I1–I4`) implemented, three new forward-looking nonblocking improvements (`I5–I7`) deferred with explicit pointers to Research Cycle 5, and two open evidence questions (`Q1–Q2`) resolved (`0` acceptance-blocking questions remaining). Subsequent edits record this final review outcome only (updating the Blueprint row to `**Kernel checked and independently reviewed**` and recording the final review summary and `I5–I7` Cycle 5 pointers in `docs/research-log.md` and `docs/m4-handoff.md`). `V`, `Hπ`, M4 and `PiHexadecimalDisjunctivity` remain open.
