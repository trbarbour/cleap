# CLeaP after #232 — what question does a certificate answer?

Review of the [design round](https://github.com/trbarbour/cleap/pull/233) and the implementation through [M1, #244](https://github.com/trbarbour/cleap/pull/244) at `7eda63b9`, including the intervening integration changes and merged U1. I reviewed [#241 at c45f29a8](https://github.com/trbarbour/cleap/pull/241) and [#245 at d03b4cd0](https://github.com/trbarbour/cleap/pull/245) separately. Pending-branch judgements apply to those revisions. This review compares source, theorem statements, generators, tests and reports. I did not build a synthetic merge or rerun Lean or CI.

## Decisions that affect merging

**Hold #241 at the reviewed head.** E10 is sound in direction, but there is a likely integration failure outside its diff. [E10's Ground.lean](https://github.com/trbarbour/cleap/blob/c45f29a8b6ae953dd86002d1f6717647c597e8df/Cleap/Std/Ground.lean) moves `gn` into `Cleap.Std`. Its [AtomSurface](https://github.com/trbarbour/cleap/blob/c45f29a8b6ae953dd86002d1f6717647c597e8df/Cleap/Tests/AtomSurface.lean) uses a local open. That does not preserve the qualified old name. After the branch point, #244 added [M1Tests](https://github.com/trbarbour/cleap/blob/7eda63b9d4df0a238f019b6d0b4a44bfddeab8f8/Cleap/Bridge/M1Tests.lean) with four uses of `Cleap.Tests.AtomSurface.gn` at lines 45, 102, 104 and 244. Replace them with `Cleap.Std.gn` on the combined tree. Build `Cleap.Bridge.M1Tests` and `Cleap.Bridge.AuditAll`, check public constants and coverage, and exercise both the M1 number record and E10's optional readable theorem. A clean textual merge cannot catch this. I found it by inspection.

**Hold #245 until the inventory normalisation is coherent and the branch conflict is resolved.** The open review on [Inventory.lean](https://github.com/trbarbour/cleap/blob/d03b4cd0a2e01aeea4fdd8152f8ec3d8034d9bea/Audit/Inventory.lean) is material. `auditJobImports` maps the raw examples while `replaceEntries` normalises them. Two identical example entries can produce one inventory entry but two generated imports in the same write. Build both outputs from one normalised value. Reject a repeated module with conflicting descriptions instead of picking a winner. Verify one write, rebuild, check, then a second write with no diff. Include M1 and E10 together in this test. These recommendations concern the code PRs. This review changes documentation only.

## The milestone and its next test

[The previous review](REVIEW-R1-A1-G5-G6-V16-P15-E9-U1.md) asked for one private query that crossed several proof boundaries. [M1Client](../Cleap/Bridge/M1Client.lean) now does it through public commands. For public `x`, private `y`, and result `y` under `x ≤ y ≤ 3`, the generated graph is exactly `x ≤ v ∧ v ≤ 3` on natural numbers.

| Input | Established | Evidence the client still supplies |
| --- | --- | --- |
| 2 | Coverage of both 2 and 3. [M1Tests](../Cleap/Bridge/M1Tests.lean) shows one valuation cannot represent both. | The proof that 4 is excluded comes from the readable equivalence. No absence rule applies. |
| 3 | Coverage of 3. | A short consequence of the equivalence shows uniqueness. |
| 4 | The enabled root `letFree` returns `letFree(guardJoint)`, excluding every total output. | No enumeration or user contradiction proof. The same result survives a zero-budget round, beside its cut. |

This is the strongest evidence yet for the architecture. The same graph serves as the source of positive claims, an independent arithmetic explanation and a check on negative evidence. The tests establish eventual representation under the stated schedule assumptions. They do not claim that a particular round enumerated all solutions.

### [M1 findings F1–F6](reports/REPORT-M1.md)

**Make the question explicit before adding the first value-specific scheme.** [Request](../Cleap/Bridge/NegTable.lean) still takes a total output `v`. The client supplies 2 when asking about absence at 2 and 4 when asking about absence at 4. That convention works with today's all-absence library. Once a rule can exclude a single value, a request at input 2 carrying 4 can be answered correctly about 4 while leaving the intended absence question unresolved. The scope tag on the answer helps the reader, but cannot recover the caller's intention.

| Request | Decisive positive evidence | Decisive negative evidence |
| --- | --- | --- |
| Is `v` an output at `x`? | Graph membership for this value | Refutation for this value, including an absence proof specialised to it |
| Is there any total output at `x`? | A particular total output with membership | Exclusion of every total output, including all private realisations |

Use two request constructors or an indexed family with distinct reply types. Provide a one-way conversion from absence to exclusion. An absence request needs no dummy value. Keep domain failure, absence of a certificate and operational cuts separate. For multiple enabled rules ensure a value-only success cannot hide an absence proof requested by the user.

* **F1.** Accept the number route deriving realisation from its recorded root and typing laws. The agreement test `t5` is important. Keep a common checked record interface and allow different evidence construction behind it. Refuse unsupported binder selections explicitly.
* **F3 and F5.** Add a witnessed “has a result” reply. A concrete value with a source proof is sufficient semantically. If it is advertised as found by a round, also supply representation in that round. An existential in `Prop` alone supplies no executable witness. For `bounded`, choose `x` when `x ≤ 3` and use `graph_iff`. This decides existence for the entire example without search. Keep the schedule conditions on a separate coverage corollary. Use `bounded_val` to associate each represented result with its private read where helpful. Do not require a unique private witness in general.
* **F4.** Adopt value exclusion with a more precise premise. Invert any derivation of the requested output and prove that *every* compatible environment violates a necessary guard. Substitution of the output for a private variable is valid for the identity return in M1. For `let y := free; guard (y = 0); return 1`, substituting the requested 1 for `y` would falsely exclude an actual result. Require a proved inverse relation or use the checked readable equivalence. Keep this example as a regression.
* **F6.** Next, make one query with two public endpoints `lo`, `hi` and a private `y` returning `y` when `lo ≤ y ≤ hi`. Prove existence iff `lo ≤ hi`, using `lo` as a witness, and absence when `hi < lo`. Run it with the private binder between the public ones as well. Test swapped endpoints, equal endpoints, exclusion outside a nonempty interval and a zero budget. This forces the negative record to consume the actual selection and opened body. It also tests that private placement cannot change the public interface.

## Negative evidence and arithmetic

### [R2 proposals 1–4](reports/REPORT-R2-NEG.md)

The change to table-aware search resolves the overlapping-rule objection in #232. Selecting roots while allowing library subproofs is a good default. Keep naming the disabled roots used below the top. There are now three separate completeness questions. Did we find an enabled admissible certificate if one exists? Did we list every applicable root? Do the declared schemes cover every semantic refutation? Only the first two belong to the checker. In particular a mathematically valid universal proof can be outside `AdmA`.

1. **Prove the visit bound with a narrow interpretation.** Structural induction on [admCertN](../Cleap/Bridge/AbsSearch.lean) should bound the counted recursive visits by source tree size. It is not a bound on all work. `jointFalse` can scan the leading guards again at each suffix of a long successful guard chain. The sum of these scans can be quadratic even with linear recursive visits. The private bounds check counts as one visit. Measure atom inspections and repeated per-root work separately before optimising.
2. **Finish B10 for `numB` as a reusable law.** M1 has already delivered the first-leading-number record using the hole implementation. Avoid another route. Derive the law for the standard number decoder from admissibility, then lift it to a typed selection alongside the existing realisation direction.
3. **Integrate A2 behind one extended library.** Use the existing R2 library as a compatibility test. Require embeddings preserving root, scope, admissibility where claimed and the meaning of old certificates. Avoid maintaining two independent copies of the structural rules. Distinguish a stronger checker from a changed declaration of what counts as evidence.
4. **Retire `NamedChecker/onTable`** after moving the label-swap and disabled-root tests to the live path. Keep the counterexample to filtering a global first success.

One additional interface issue appears in [TableChecker and Outcome.status](../Cleap/Bridge/NegTable.lean). A generic checker can have an incomplete single search that always returns nothing and a sound, exact listing that finds a certificate. The fields permit this. `Explained` carries the requested list, but the status exposes it only on certification. The display could say “no certificate found” while holding a checked one. This is a proposed generic regression, not a failure of `libTableChecker`. When listing is requested, promote a returned certificate of the requested scope or require coherence of the operations. Also distinguish exact root membership from “one per root”. The membership equivalence alone permits duplicates. Require uniqueness or normalise by root for display.

### [A2 proposals 1–7](reports/REPORT-A2.md)

* **1–3. Adopt the case, projection and choice rules.** The zero branch also excludes bottom by environment monotonicity. The successor premise must cover arbitrary tails, including partial ones. Keep the uniform certificate as a special case. A match whose arms require different evidence motivates the split. Avoid the universal claim that every body containing a match lacks a uniform proof. A contradictory outer guard can settle it first. Read projection chains in the environment induced by their bindings. For absence of a choice require both alternatives even when nested under the private binding.
* **4–5. Adopt the checked linear combination and the explicit read conditions.** Multipliers on inequalities must be nonnegative, while equalities permit either sign. A zero multiplier omits a whole premise from a refutation. It does not make a demanded operand of the source program optional. Retain the conservative refusal of unhandled cancellation, and decide an independent atom in the outer environment. Distinguish an actual failed decode from failure of the translator.
* **6–7. Consolidate the certificate language before widening search.** Give the extended `RuleLib` one structural recursion over the trees. Keep the old leaf conversions and remove the transitional duplication. Generalise the checked vector equation to `freeN` with an explicit ordering of binders and atoms. Either a store closer or Fourier–Motzkin elimination can propose multipliers. Only the small constructive checker needs to be trusted by the proof.

Use [AbsCases](../Cleap/Bridge/AbsCases.lean) to distinguish three failure modes before adding a third variable.

| Natural constraints | What the test should demonstrate |
| --- | --- |
| `1 ≤ y`, `1 ≤ z`, `y + z ≤ 1` | Every pair is satisfiable. Adding all three yields `1 ≤ 0`. Multipliers `[1,1,1]` should check, while the current single/pair candidate search must miss them. |
| `2*y = 2*z + 1` | No natural solution, but rational solutions exist. Searching harder for the same linear combination cannot settle parity. Use a separate checked divisibility rule. |
| `1 ≤ y`, `1 ≤ z`, `y + z ≤ 2` | A positive witness `(1,1)` prevents any sound refutation. |

In the first case an empty bounded search must not be advertised as exact for the set of all valid multiplier certificates. Keep admissibility independent of the happenstance of which candidates a heuristic happened to try. Supply an explicit decision procedure for any narrower admissible fragment or decline the exactness claim.

## Reading graphs and generating mixed queries

### [U2 proposals 1–3](reports/REPORT-U2.md)

1. **Adopt the enlarged fragment.** [GraphRead](../Cleap/Bridge/GraphRead.lean) preserves `succ ⊥` with a larger approximation type. The free-number lemma uses total extension and monotonicity, then the one-point rule eliminates a returned witness. The distinction between a numeric predicate and the full source graph matters. Keep the theorem that a represented value really is a numeral in the soundness corollary. A formula over numbers alone cannot establish that.
2. **Add both elimination laws with explicit side conditions.** For result `y + k`, use `k ≤ v ∧ P (v - k)`. Without the lower bound truncated subtraction admits spurious results. Test `v = k - 1` for positive `k`. Substitute `y = e` when `e` is independent of `y` and denotes a natural in the same environment. Preserve the other guards and any definedness premises. An arbitrary linear equality needs separate divisibility and sign reasoning.
3. **Generalise the total-extension lemma to products**, using componentwise extension and proving the converse by a permitted free value. Two existential numbers for a private pair must be shared across all its projections. A repeated first projection should never receive two independent witnesses.

### [G7 proposals 1–4](reports/REPORT-G7.md)

**Support projections in results.** The reason is expressive and semantic. Returning `(p.1,y)` can expose dependence on a public input that returning `(y,y)` hides. The number of generator cases is a cost estimate. It should not determine the language. Start with projections of a variable directly bound to `free`. Ship the lift, source extraction, goodness and legality together, with typing, key and graph tests. Until then keep the named refusal. Test both fields on unequal data, a repeated field, and an ignored partial second field at the source level. Do not force a whole pair solely to observe one field.

**Use one simultaneous private extension for independently allocated free binders.** Compose the disjoint footprints in one realisation, prove public agreement, preservation of earlier observations and final domain membership. Require a lemma relating this construction to the ordered source bindings. Keep sequential extension when a later binding depends on an earlier result. The mutation in `G7Regressions.t2` shows why public agreement alone will not do. A2's contradiction proof establishes absence for a given input. Positive coverage still needs a separate realisation argument.

**Unify the operand paths and add readable joint claims.** Retire the older all-field path after a specialisation lemma and the old cancellation tests pass. [G7Client](../Cleap/Bridge/G7Client.lean) already requests mixed public inputs in both orders and one private binder of either supported type. Preserve the hand-target comparisons. Derive the readable input from binder data in source order and reuse U2 and E10's record. Keep refusals for a second private binder and fields from two pairs until their witnesses are covered. A joint graph is useful even when no arithmetic restatement is available.

## Keys and allocation history

### [P16 proposals 1–3](reports/REPORT-P16.md)

1. **Adopt the future-frame rule and document the fallback.** The fixed-region monotonicity lemma explains why an extra compatibility predicate was unnecessary. Where the frame already occupies the required region, the conditional obligation can be vacuous. Retain a test at a genuinely free region as well as both discovery orders. Record which proof form succeeded. A failure caused by a broken generator or resource limit should remain distinguishable from the known fixed-parameter limitation.
2. **Record the captured parameter case as missing evidence.** The changed internal group statements are reasonable. The public fuel wrapper is the compatibility boundary. The reported drop from 215 to 195 entries includes fixing an unused region binder and adding a fixture. It is not a measure of how many programs required the new continuation theorem. K4 remains open.
3. **Generalise parameter hypotheses locally when a group actually needs them.** Carry the stronger premise through captured parameters and check that callers can supply it. Derive the public wrapper when possible. A fixed-frame function cannot be promoted merely because it occurs inside a group. Keep a paired example where the older proof succeeds and the stronger premise is unavailable.

### [V17 proposals 1–4](reports/REPORT-V17.md)

1. **Record separate claims for denotation, exposed sites and history.** Refine the proposed wording. [sameUses](../Cleap/Bridge/Regions.lean) compares path/kind multisets. It is stronger than a simple support inclusion and different from semantic `ConformsRef`. The flat implication `sameHistory_of_sameUses` concludes `SameHistory a [] b []`, with empty origins. Nested identities after instantiation and actual origins require their own checks. Preserve `OriginsIn`, the nested relabelling counterexample and the owner permutation results including folded uses.
2. **Build the record-guided production validator next.** Match each occurrence once, checking its literal base and digit, receiver, enclosing unit or lambda, and recursive consumption context before inlining. Compare in parallel with the existing checks on supported lifts. Keep `mutTwo`, `mutConst`, digit aliases and a swapped receiver. Maintain the current production refusals until both positive coverage of intended shapes and these refusals are demonstrated. Hand-written levels still need their own route.
3. **Use the emitting declaration as the provenance key.** `addC` and `addTwo` show why equal histories cannot identify a declaration. A name locates a record. It does not establish body correspondence. Test stale records, import conflicts and rollback, and verify the link to the current declaration on consumption.
4. **Prefer emitter-generated standalone lambdas** with a checked tie to the original body, plus an independent structural walk. A definitional equality alone can erase the distinction the history check is meant to observe. Keep captured data distinct from captured supply. A closure can share its captured argument and still receive fresh supply at each application.

## [E10 proposals 1–3](https://github.com/trbarbour/cleap/blob/c45f29a8b6ae953dd86002d1f6717647c597e8df/doc/reports/REPORT-E10.md)

1. **Yes, make `N` an owned lift.** The current two-instance pin is an honest interim check. Merely moving the instances would not bring the type under the owner scan. Add the contract and Y7 checks, split out a designated number bridge module, and move `HoleScalar` and `AtomField` there. Make the three test instances local unless each has a canonical implementation the owner is prepared to support. Check an importing client with competing instances and both import orders before dropping the pin.
2. **Move `num` and `add` out of test namespaces together** once the pending branches are integrated. Check downstream uses of qualified names, generated names, client views and changed pins. Remove the named allowance in the same change. The M1 collision above is a good argument for testing a consumer added on another branch, even for a mechanical rename.
3. **Adopt the D29 record discipline.** [E10's generator](https://github.com/trbarbour/cleap/blob/c45f29a8b6ae953dd86002d1f6717647c597e8df/Cleap/Bridge/GraphGen.lean) checks the recorded route and theorem type. Preserve the negative name-collision tests. Registration authorises a proved equivalence of the right shape. It does not guarantee simplification or constructive decidability of the right side. Keep the ordinary axiom audit on derived claims. Test a diamond where two modules independently register different readable theorems for the same query. Refuse ambiguity rather than choosing by import order.

The exhausted-walk fix and the reconciliation of P15's six extra entries are good resolutions of #232. Keep reporting unexpanded dependencies. Completing a deliberately restricted traversal establishes absence only within its declared scope.

## Integration policy

* **[I1](trace/I1.md) and [I2](trace/I2.md).** Keep global checks as nonvacuous invariants and local counts by module. Model the current pins as a map keyed by module and family. Its keys may grow independently, but edits, renames and deletions are real changes. Concurrent edits to one contribution deserve comparison. Two declarations can exchange profiles while leaving totals unchanged. Keep per-declaration policy enforcement and named client checks. Move the remaining global key inventory to local facts with global dependency classification recomputed in CI. A callee gaining keys can change a caller's classification without editing its module.
* **[I3](trace/I3.md).** Retain `-O0` for the Cleap library given the reported compilation saving. Benchmark a representative generated client as well as the audit executables before enabling precompilation or making runtime claims. Keep the stack and latency triggers. The KicsLean-only benchmark cannot measure this change.
* **[I4a](https://github.com/trbarbour/cleap/blob/d03b4cd0a2e01aeea4fdd8152f8ec3d8034d9bea/doc/trace/I4a.md).** Approve deriving imports from inventory with the fix above. Git applies the union driver to entire files, including any handwritten text outside markers. Prefer tiny generated import modules with ordinary merge semantics for the importing audit logic. Validate marker uniqueness and preserve explicit errors for deleted or conflicting contributions. [InventoryMain](https://github.com/trbarbour/cleap/blob/d03b4cd0a2e01aeea4fdd8152f8ec3d8034d9bea/Audit/InventoryMain.lean) reads files from the selected tree but gets the example list from the compiled inventory. A stale binary can rewrite newer entries away. Bind write mode to a fresh build of the same checkout or refuse a mismatched tree. Test a new example added after compilation. CI should check without rewriting.

**I favour a merge queue if available.** The #241/#244 interaction is exactly the gap between passing a branch and passing its combination with current main. Test the prospective merge without requiring every author to merge main repeatedly. As an interim measure, prioritise combined-tree checks for namespace changes, generators, module inventories and audit policy. Preserve the existing fast path for isolated documentation.

## Recommended order

1. Resolve the two integration findings, then finish number ownership and the public namespace migration.
2. Separate existence from value requests. Deliver the two-endpoint client with an explicit witness, an absence certificate and a value-specific exclusion. Include a zero-budget run and both binder orders.
3. Integrate A2 with explicit checker limits, support projected results and readable joint graphs, then extend to two private witnesses. In parallel validate V17 records against production bodies before relaxing refusals.

The enduring design rule is to state the question, the observation domain and the evidence needed for an answer independently of search strategy. M1 makes this testable in a small client. Keep that client as a permanent acceptance test.
