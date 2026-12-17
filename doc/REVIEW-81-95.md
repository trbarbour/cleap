# CLeaP design review after #80 · Typed answers, translation and solver progress

17 December 2026 · [Revision 0959dd5](https://github.com/trbarbour/cleap/tree/0959dd510abbb426618a371a59bc69d8e15c0c32) · #81–95 and the merge of [#79](https://github.com/trbarbour/cleap/pull/79), previously reviewed as a proposal

**Proceed with B1, then P1.** I would keep D39, the separation of raw evidence, derivation-dependent fuel and the default slice policy. The strongest result of this round is that N2 matters to a real translation proof. The most important remaining gap is the distance between a conditional coverage theorem and a guarantee that running longer will find a witness.

| Decision | Recommendation |
| --- | --- |
| B1, public evidence | Fix the interpretation and the origin of the context. Include all evidence used to award a capability in its audit. |
| P1, products | Require scope in the conservation theorem. First mechanise the counterexample below. |
| V2, completeness | Use `CmpF` as the general interface. Keep `Cmp` as a stronger, convenient special case. |
| V2, checked operations | Register the mathematical operation once. Prove demand order separately. |
| K1, progress | Keep `Progress` as a sufficient contract. The solver used in the tests fails it on `x = 4`. |
| K1, scheduling | Keep the slice default. Decline the proposed switch at K3. Test reuse of checked results on identical solver inputs first. |

## 1. Typed answers and public evidence · #79, #81–90

[The previous review](REVIEW-63-79.md) examined #79 before it merged. #81 corrected D12's refusal condition and adopted D39. #82–84 implemented the repair and migration. [`wellTyped_success`](../KicsLean/SortedAnswers.lean#L396-L412) preserves **the same value at the same fuel**, allowing the valuation to change. That is the right strength. A canonical witness for some value would not suffice. The [negative controls](../Cleap/Tests/SortedAnswers.lean#L97-L166) distinguish a wrong context, a cross-type alias and an irrelevant malformed assignment.

#86 proves [typing of unification](../KicsLean/SortedUnify.lean#L115-L135) for naturals and also for Booleans. #87 generates typing and, where available, [conservation](../Cleap/Meta/Typing.lean#L307-L344). Update Q24. Its text still treats unification as the main open risk and names the old theorem. The current result is `answers_iff_raw`, conditional on `FlatCtx`, typing at every fuel and the relevant instances. #88 and #90 improve the vocabulary. Keep `TypeCode` for the represented object-language type, `WellTypedValuation` for an assignment and `Compatible` for the map. The latter remains necessary even when two differently typed values have the same encoding.

### Why the demotions were right

#85 and #89 distinguish a true equation between observations from evidence that the translation uses its declared context correctly. [`e1p` and `e5`](../Cleap/Bridge/Capability.lean#L55-L95) retain their typed equations and register as `sourceRaw`. With no data roots, [the two answer relations agree for any program](../KicsLean/Answers.lean#L33-L52). That fact alone cannot certify a pair matcher. Restore the stronger status when the typing proof exists. Allow `SourceLevel.of_raw` with the exact conservation theorem as a proof route for binding queries. Do not infer a joint pairing from that route.

### B1 should make the capability reproducible

I would store a record for each query containing the generated context, original declaration, extracted term, interpretation, encoding, program and the evidence used. A handwritten proof of the fixed statement is welcome. Three details matter.

1. **Origin.** [`statementOf`](../Cleap/Meta/Capability.lean#L207-L226) checks that the name `q.ctx` exists and checks the type of `q.typed`. The [lifter](../Cleap/Meta/Lift.lean#L1060-L1086) can omit a context. A matching name alone does not establish that the generator supplied it. Record the query-to-context association when emitting it and consult that entry. Test a query for which generation declined, followed by an unrelated declaration with the expected name. Keep a separate route for an independently proved context reconstruction if desired.
2. **Dependencies.** The [registry](../Cleap/Meta/Capability.lean#L247-L259) stores the pairing theorem. The [reported evidence](../Cleap/Meta/Capability.lean#L320-L321) for a registered result is that theorem alone, and [the profile](../Cleap/Meta/Capability.lean#L425-L430) follows those dependencies. A separately checked typing proof need not occur in the pairing proof. Likewise [`checkedOf`](../Cleap/Bridge/Extract.lean#L360-L376) uses instance synthesis to choose an operation and discards the instance term. Include those dependencies in the capability audit, or label the current profile as applying only to the pairing. Test with a hand proof whose dependency profile differs from the pairing's. This is an evidence-reporting gap. It does not invalidate the kernel-checked equation.
3. **Reading.** [`SourceLevel`](../Cleap/Bridge/Statement.lean#L36-L44) still uses binding answers. V2's joint pairings are separate, as planned. For a demanded true atom returning zero, a binding cut cannot certify the joint result. Select the reading from the query and report it. [`answersA`](../KicsLean/AtomGuard.lean#L418-L424) still repeats the existential and requires the search classes. Use `answersWith` specialised to a separately available joint interpretation, then prove the executable instance agrees. Preserve refusal reasons as well as keys. [The round currently records IDs](../KicsLean/BranchSearch.lean#L74-L90). Distinguish a key clash, a dead field and a wrong type before discarding the probe.

One related audit check belongs in #87's follow-up. [`axiomsOf`](../Cleap/Meta/Audit.lean#L113-L151) assumes cycles occur only through unsafe code, while `pathTo` now explicitly handles inductive/constructor cycles. Skipping an active node terminates a traversal, but caching its incomplete result for later roots needs justification. For edges `A → B → A` and `A → X`, visiting B before X can cache B without X. Compare the memoised result with fresh reachability from each member of a real generated group, in both traversal orders. If they differ, share a dependency set across each strongly connected component. I have not established an incorrect axiom report in the current examples.

### P1 needs a stronger premise than flat conservation

Consider this **proposed negative Lean test**, using the existing raw binding semantics. Give roots `p` and `q` type `Nat × Nat`. Write `p₀` and `q₀` for their field-zero IDs. Guard a constant result by the following list.

| Binding | Why it passes the local type test |
| --- | --- |
| `p ↦ alias q` | Both roots have the same product code. |
| `p₀ ↦ ctor 0 0` | Zero is legal for a natural. |
| `q₀ ↦ ctor 1 1` | Successor is legal for a natural. |

[Field typing and compatibility](../KicsLean/Sorts.lean#L154-L191) are independent of whether the parent was opened. Assign both roots the malformed pair encoding `app 0 []`. Assign zero to `p₀`, successor of zero to `q₀` and zero to the latter's child. Fill other positions with zero. This is coherent because the two malformed parents have no arguments. The raw guard succeeds.

In a well-typed coherent valuation both parents have two fields. The alias forces their trees equal, hence their first children equal. The two constructor demands contradict each other. **There is no replacement witness.** This example deliberately violates scope. It is neither a generated query nor a counterexample to #82, which excludes product roots. It defeats a proposed extension obtained simply by dropping `FlatCtx`.

For P1 require that every inspected child be justified by a parent decision along that path. Repair trees from roots, retaining legal heads and recursively repairing their fields. Use a canonical inhabitant at malformed heads. Derive live children from the repaired parent and fill absent positions consistently. Prove that equal trees of the same type repair equally and that all demanded paths survive. Test a positive case with both parents opened and aliased and an arbitrary shared field value. Separately restore typing for pair **scrutinees** in `e1p` and `e5`. That smaller task need not wait for general product-valued free roots.

## 2. Answers to the [V2 design questions](TASK-V2.md#what-to-report-back) · #91–93

**Keep both completeness statements, with one direction of reuse.** [`CmpF`](../Cleap/Bridge/PairCompleteF.lean#L73-L99) chooses fuel after the source derivation. Use that as the interface for composing recursive programs. Retain `Cmp` when a single target term suffices. `Cmp.toF` needs no refinement premise. Refinement matters when raising two independently sufficient fuels to their maximum. Keep one general top theorem and derive convenient special cases. In particular a proof in `Prop` of the existence of fuel does not itself implement an executable fuel estimator.

**D38 should describe what consumes fuel.** [`recL_succ` and `recL_hole`](../Cleap/Bridge/PairRec.lean#L156-L173) distinguish traversing an existing constructor from narrowing. Known numerals can require zero narrowing fuel even when evaluation does substantial work. Use maximum for independently funded premises and account for each nested narrowing on the same path. Avoid promising a total work bound. Generate [`StepMono` and the support premises](../Cleap/Bridge/PairRec.lean#L382-L388) before broadening the fragment.

**Mutual recursion.** Start with two functions descending on the same predecessor with fixed parameters. A family of results indexed by function identity, or a product recursor with lazy projections, is worth trying before adding a general clause language. Prove projection preserves demand. For example, one component can return zero while the other fails. Eagerly computing the whole product would lose zero. For steps allocating choices or variables, first give distinct iterations disjoint supplies while references to the same recursive result share its supply. Test a two-step binary choice with four independent histories and a duplicated read of one result with only two. A reader extension alone cannot deliver those laws.

**D35 can abstract over order for observations.** [The two completeness proofs](../Cleap/Bridge/PairChecked.lean#L261-L288) need the same values and combine the same thresholds. For more arguments use an explicit permutation of the triggering positions, keeping the precondition before other demands. Prove invariance of total observations under the allowed permutations. Keep the actual callee order in the operational rules and tests for cuts, cost and bounded prefixes. Do not generalise this to arbitrary reordering of partial expressions. Adopt [`CheckedOp`](../Cleap/Bridge/CheckedOp.lean#L19-L25) as the registration duty for operations read this way. Its law describes ground behaviour. It cannot by itself justify changing which arguments are demanded. #93's [refusal of rigid recursion](../Cleap/Bridge/Extract.lean#L474-L481) correctly preserves that boundary.

**Does N2 supply the right hypothesis? Yes, at the joint boundary.** Two holes can unify on the same undecodable tree. Equality of trees alone cannot yield a source numeral. [`DecOK`](../Cleap/Bridge/PairUnify.lean#L161-L178) on one operand suffices because successful unification gives equality. [`paired_ofFT`](../Cleap/Bridge/PairUnify.lean#L404-L412) restricts soundness to the valuations already admitted by the denotation. Keep the local law and derive it from typing where needed. N2's conservation theorem can change a witness. It cannot supply a decoding fact about the original valuation in the middle of a proof. Completeness still has `NatOnly`, a restriction to lift deliberately for mixed contexts.

### What the V2 examples establish

The zero-coefficient failure test and mixed-history mutant are particularly valuable. They test preserving demand and sharing even where ordinary arithmetic would suggest an optimisation. Keep both. I would amend the [completion record](reports/REPORT-V2.md#1-criteria-and-theorems) in four places.

- **F7.** [`Supp`](../Cleap/Bridge/PairComplete.lean#L305-L312) still lacks the promised guard case. Top-level binding works through operand supports. A guarded let-bound value or recursion step remains a separate obligation. Track roots read by the bindings, including alias targets, as well as the continuation. Retain `NoAtom` on unifier operands until a joint unifier law exists.
- **V4 and T4.** [`mixQ_paired`](../Cleap/Bridge/PairRecGen.lean#L236-L240) tests recursion over choice. [`sumTwo_pairedA`](../Cleap/Bridge/PairUnifyGen.lean#L200-L204) tests a fixed target against a hand term. [`t4_sumTo`](../Cleap/Bridge/ExtractRecTests.lean#L26-L37) reads an inlined copy. Add the requested choice of two `sumTo` targets and one theorem connecting the reader and target of the very same declaration. A typed open source context for parameters would eventually avoid the copies.
- **T5.** [`bothQ`](../Cleap/Bridge/ExtractRecTests.lean#L81-L95) matches two numbers. Add a refusal for a single product scrutinee as specified.
- **T6.** [`t6`](../Cleap/Bridge/PairUnifyGen.lean#L30-L60) returns `y`. Its exact set is `{0,1}`. That projection alone cannot distinguish `{(1,0),(2,1)}` from `{(2,0),(1,1)}`. Prove the joint relation over the two IDs now, or test a mutant `x = 2 − y` restricted to the same two y values. Carry the pair-valued source test into P1.

## 3. Answers to the [K1 design questions](TASK-K1.md#what-to-report-back) · #94–95

### Progress is conditional, and the test solver has a concrete limit

Keep [`Progress`](../KicsLean/SolverProgress.lean#L28-L32) as an optional law of a solver **with its driver**. For each satisfiable store, every sufficiently large driver budget yields some checked model. A model-size bound is unnecessary in this qualitative statement. An explicit threshold function or a bound in terms of a supplied satisfying assignment is useful for quantitative reasoning. A weaker contract restricted to reachable compiled stores is sufficient for a particular backend.

The K1 examples use [`combSolver`](../Cleap/Tests/ExactStore.lean#L41-L47). Its [box](../Cleap/Tests/Constrained.lean#L33-L39) tries coordinates 0 through 3. Consider the satisfiable one-column store `x = 4`. No trial works, no sound closure can succeed, and the solver returns unknown. [`solveW`](../KicsLean/Solver.lean#L69-L85) calls `solver Γ` without passing fuel. Unknown terminates that attempt. Larger fuel simply repeats the same decision on the same store. **`Progress combSolver` is false.** Pin this for all budgets alongside the always-unknown control. It is a limitation of the test solver, not a soundness defect.

For a constructive reference implementation, enumerate bounded boxes over the actual finite columns, expanding the radius fairly. Include negative integers for unrestricted integer columns. Given any model, the maximum absolute value on those columns supplies a sufficient radius. Make the radius an explicit stage input or carry resumable enumeration state. Prove the corresponding staged progress law. Counting a whole exponential enumeration as one solver step would give a misleading cost contract. Model discovery also says nothing about eventual refutation of unsatisfiable stores. Give that a separate law if the language promises eventual decisions.

### The remaining L19 theorem

[`searchPStages_complete`](../KicsLean/BranchRounds.lean#L395-L406) starts with an **exhaustive last result**. [`witnessed_on_path`](../KicsLean/SolverProgress.lean#L101-L108) assumes a credit path and membership of the answer in that round. Neither establishes eventual visitation. An infinite sibling may prevent global exhaustion forever while a shallow solution is found immediately.

Prove a local discovery theorem for a finite successful joint derivation. Show how its decisions survive refinement and certified pruning, bound the breadth-first prefix that must be visited, and obtain an actual path and answer membership from sufficiently large stages. Then use delivery and progress. Track a stable store or a uniform threshold for the stores encountered. The quantifiers matter. A separate threshold for each store does not give one threshold for an endlessly changing sequence of stores. A witness certifies nonemptiness of the covering region. It need not be the very valuation whose coverage was proved.

### Split, reserve and repeated checks

- **Split.** [Larger shares first](../KicsLean/Parallel.lean#L342-L345) changes small-budget latency and leaves the worst-child lower bound unchanged. Keep it for reproducibility. [K3](../KicsLean/BranchDelivery.lean#L154-L165) is a useful sufficient bound. For a known path a sharper bound can be computed backwards. Start at required leaf credit `L`. At each edge with fanout `k` and charge cap `c` replace the requirement `r` by `k * (r + c)`. This accounts for where charges occur. For two binary edges, a charge of 5 on each and a leaf target of 1, this gives 34 versus K3's 44. Indeed 34 splits to 17, leaves 12 after the fee, splits to 6 and leaves 1 after the second fee.
- **Reserve.** Keep the default slice and offer a small constant reserve for workloads seeking early witnesses. [B6 and wide](reports/REPORT-K1.md#3-k13-the-leaf-reserve) show opposing outcomes. A reserve is local to one share. A later fork can divide it away. A fraction has the same small-share tradeoff. I would decline the proposed switch to `L` after K3. By construction the slice already delivers `L` on that path then, and different paths have different thresholds. If comparing schedules, interleave occasional reserve rounds with an unbounded subsequence of ordinary rounds and measure time to first witness and to certified closure separately.
- **Policy laws.** [`FeePolicy`](../KicsLean/BranchPrune.lean#L287-L316) permits spending the whole share. The spending bound alone cannot imply delivery. Generalise K3 to policies with a uniform charge cap, using [`reserve_fee_le_slice`](../KicsLean/BranchReserve.lean#L33-L44). The staged and parallel interfaces still take a natural slice. A change to `fairPStages` alone cannot select a policy per stage.
- **Repeated checks.** Comparing entire maps will miss useful reuse. [Choice children](../KicsLean/BranchSearch.lean#L67-L72) extend the map even when a pure control choice leaves the arithmetic problem unchanged. Start with exact equality of the compiled solver input, including column order, and the same solver and allowance. Cache checked evidence or the identical bounded result. Never reuse an unknown to suppress a higher-budget attempt. Revalidate a stored model against changed constraints and the branch before publishing it. Measure store construction separately. If saved fees are refunded, bounded behaviour can change, so treat that as a new policy.
- **Counters.** [`prune`](../KicsLean/BranchPrune.lean#L320-L327) counts positive-fee guard attempts and `leafCall` counts nonempty-log leaf attempts even at zero fuel. A failed store build can skip the driver entirely. Call these *check attempts*. Distinguish them from actual invocations of `solver Γ` and allocated fuel. For B6 the split at 11 is 6 and 5, leaving 1 and 0 after slice 5. At 12 both get 1. Add 12 to [`p1_least`](../Cleap/Tests/ReservePolicy.lean#L52-L59), which samples 1, 2, 10 and 11. Prove the interval or enumerate all smaller credits before reporting a minimum.

### Prefix and task bounds

Keep `k = 0` inline for both chunked implementations. [`parPChunked`](../KicsLean/BranchParTasks.lean#L37-L56) binds its prefix once. Inside [`gprefix`](../KicsLean/BranchPar.lean#L37-L53), the recursive call projects from two syntactically identical `glevel` applications. Bind the level result once before projecting. An optimiser might already share these expressions. Neither a result equality nor this source inspection determines the actual compiled cost.

K1 explicitly leaves the requested measurement undone. The binding-round observation about `prefixUpTo` and `recordAll` cannot settle the pruned case. Count actual probe entries, store builds and solver calls in a benchmark build across fork depths, with a wide frontier and an exhausted prefix. Compare against the logical node count and a shared-level version. Keep task limits, total work and elapsed time as distinct claims.

## 4. Adoption order and verification

1. **B1.** Make the public reading and evidence dependencies explicit. Preserve refusal reasons. Add negative tests for context origin, independent typing evidence and the wrong reading.
2. **P1.** Mechanise the malformed-pair example first. Prove scoped repair and joint T6, then restore the pair capability rows. Require this evidence before constrained capsules can hide private variables.
3. **In parallel with those design steps**, correct Q24, D25 and the V2/K1 completion records. Establish the fixed-box negative control and a conditional local discovery theorem before choosing a more elaborate credit schedule.

I checked PR descriptions, discussions and changed-file inventories for #81–95, the merged design, relevant Lean definitions, theorem statements, tests and reports. GitHub CI reported success at all fifteen PR heads. I reviewed #79's merged design in light of #81. Lean and Lake were unavailable locally. The new counterexamples and proof plans are analytical proposals, and I made no runtime measurements. This review changes documentation only.
