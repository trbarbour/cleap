# CLeaP design review after B3, K3, P3 and S5

18 December 2026 · [Reviewed revision c990faa](https://github.com/trbarbour/cleap/tree/c990faa82fc6fd3c3313b9258833657650796d6d) · PRs #132–140 since #131

**Continue with the present architecture. Make the next milestone a generated source-to-search proof for a recursive query whose answers require unbounded fuel.** S5 has established the most interesting part of the feasibility argument. B3 now makes it possible to say precisely what that proof would buy a user. Two proposed shortcuts would obscure the result. Solver progress at the root says too little about discovery, and independent existence proofs for two fields say too little about a pair.

This is a design and source review. [CI on the reviewed revision](https://github.com/trbarbour/cleap/actions/runs/50318968674) passed. I did not rebuild Lean locally. The counterexamples and proposed proof strategies below are reasoning from the definitions, without new machine-checked declarations.

| Work | What I would count as implemented | Decision still needed |
| --- | --- | --- |
| [B3](reports/REPORT-B3.md) | Registration at a stated schedule, with distinct certification and coverage claims | Which statements entitle the interface to claim source correctness? |
| [K3](reports/REPORT-K3.md) | Checked interval closure and a genuine eventual exhaustiveness result for K7 | Adopt as the intended default after a focused preservation proof and cost improvement |
| [P3](reports/REPORT-P3.md) | Iteration and branching evidence for scalar clients of free products | Settle simultaneous instantiation before committing to a pair-result interface |
| [S5](reports/REPORT-S5.md) | Generated discovery premises and a route from supplied completeness to coverage on the demonstrated fragment | Generate the source correspondence and handle aliases separately |

## B3 · What a user may infer

### Keep three independent directions

Read [the claim definitions](../Cleap/Bridge/Statement.lean#L150-L235) as three questions, the last of which needs additional evidence.

1. **Certification.** Does a displayed witness have a valid target interpretation? Check its branch, instance and model evidence. This is a statement about execution of the lifted program.
2. **Coverage.** Given a source observation, does the specified search eventually exhibit a witnessed candidate admitting it? The covering valuation can differ from the one used to certify the displayed model. T6 is a useful permanent example. A candidate covering the pair `(2, 1)` need not print that assignment.
3. **Source soundness.** Does every result we invite the user to infer belong to the source relation? A target that faithfully executes a choice of 1 and 2 can certify both and cover a source that returns only 1. Both B3 claims can be true while 2 is spurious.

Keep the combined badge literal. For a stronger correctness claim, compose the soundness direction of the source bridge with the run evidence. For symbolic answers quantify over **all** admissible holding valuations and instances represented by the answer. Checking one model is insufficient. For a supplied view require definedness on the advertised domain and reflection into the joint source relation. This distinction will matter even more when a residual constraint represents infinitely many answers.

**F2. Adopt the projection law and add a correspondence law.** If a view returns a pair, its output coordinate must encode the actual instance. Also prove that projecting the supplied source observations gives reader observations, with the converse for a lossless enrichment. Tie the other coordinate to the declared source binding and its shared target root. Otherwise a spare root can supply arbitrary data. Even two correct scalar ranges cannot distinguish `{(0,0),(1,1)}` from `{(0,1),(1,0)}`. A constant view can trivialise a singleton specification, though it cannot produce every distinct observation.

There is a legitimate weaker contract. The first projection of `(zero, failed)` succeeds while the pair has no total observation. Label such a joint specification as restricting the query. Requiring the converse universally would rule out useful specifications. Register the laws and their dependencies alongside the view. The [current registration checks](../Cleap/Meta/Capability.lean#L530-L595) and [T6 example](../Cleap/Bridge/T6Run.lean#L204-L222) show where the distinction belongs.

### D41 and schedules

**F1. Keep direct registration independent of progress. Strengthen the sufficient hypothesis for automatic derivation.** [SchedProgress](../Cleap/Bridge/Statement.lean#L275-L281) consults a solver at the entire stage credit. Take any satisfying schedule and replace its node allowance by zero. The law is unchanged. Alternatively freeze program fuel and try S5's `call5`. Even growing both resources leaves a gap if the indexed solver needs almost the whole credit and the search divides it among children.

For a generic derivation theorem, fix a finite path, depth, branching bound, fee slice and satisfiable nonempty leaf store. Require eventually adequate program fuel and node budget, and eventual model discovery at the **allowance reaching that leaf**. One sufficient formulation uses a solver threshold that may depend on the stage. Prove success at every allowance above that threshold and prove that propagating the required allowance back through the splits and fees fits the stage credit eventually. Quantify over each fixed demand before choosing the stage. This avoids assuming budget monotonicity or a single bound for all stores. Empty logs can bypass the solver. Refutation is a separate property.

**F3, F7 and F8.** Display “per observation and fee slice”. Both modes share a valuation, with potentially different thresholds. Keep the stopping disjunction, including an earlier exhaustive snapshot. The two `certified_covered*` corollaries currently extract only `RoundsCover`, discarding `StopCovers`. Expose the full conjunction with `CoversObs` as well. An existential threshold in `Prop` gives no executable stopping rule. Register a function and its sufficiency proof separately if one becomes available.

`CoveredOn` means “every source observation in this list”. An impossible entry passes by implication, as does an empty list. If promising named positives, also require `∀ v ∈ L, Obs e v`. Keep this qualification, the supplied/reader distinction and the schedule visible in the short combined summary as well as in the detailed record.

### D32 and D39

**F4–F6.** Keep the short hand/generated dependency list, offer a full transitive view on demand and always audit the entire axiom closure. [Proof-head classification](../Cleap/Meta/Capability.lean#L467-L504) is useful provenance. A wrapper can change that classification without changing the theorem. Derive the advertised scope from the checked type, identify recognised specialisations by their actual theorem and arguments, and use a conservative fallback for opaque wrappers or missing metadata. A table of sampled rounds alone establishes neither form of eventual coverage.

Require typing for the public typed certification capability, accepting checked hand evidence on equal terms. Make that capability explicitly the conjunction of typing and certification. A proof of bare `Certified` remains valid evidence of its own statement. This resolves the W4/L22 tension without pretending that typing follows from, or is logically necessary to state, certification.

## K3 · A stronger local result looks within reach

**D40, F1.** I favour the interval closer as the eventual reference default. Keep a named no-closer control and pin existing records to their actual schedule. [defaultSchedule](../Cleap/Bridge/Statement.lean#L165) and the S5 route still select the control. Generalise the latter over the closer where the underlying theorem already permits it, then recheck every registered statement before changing the default.

I would first prove the following, which appears simpler and stronger for this backend than general monotonicity.

> At equal radius, depth, allowance and store, the two solver runs return equal remaining credit and identical ordered model leaves. The only permitted change at a leaf is from unresolved to closed.

1. Extract the two actual atoms from a successful [interval proposal](../KicsLean/IntervalCloser.lean). Their common nonzero coefficient position gives a column `k < storeWidth Γ`. Compare `lowerB` and `upperB` with [lowerOf and upperOf](../KicsLean/RefSolver.lean#L92-L117), including both signs of equality.
2. For crossing bounds `l > u`, the folds give `hi r Γ k ≤ u < l ≤ lo r Γ k` at **every** radius. The sentinels preserve these inequalities. Hence [boxStep](../KicsLean/RefSolver.lean#L205-L223) would already return `.unknown`. The converse fails for a satisfiable point outside the box, such as `x = 5` at radius 3.
3. Induct on the depth of [solveW](../KicsLean/Solver.lean#L69-L85), generalising credit and store. At a successful closure both sides spend exactly one call. Otherwise they take the same step. At a split, equal residual credit on the left gives identical input credit on the right. Use a pointwise relation on the leaf lists to retain order and multiplicity.

This argument concerns a solver invocation. Earlier pruning by the search can change node consumption and stopping. Prove any whole-round guarantee separately. Keep generic budget monotonicity as a useful later lemma for `solve f`, where depth tracks budget. Increasing independent depth can let a left subtree consume credit previously available on the right.

**F2–F4.** Adopt class-relative refutation progress. Start with the upward-closed class containing a crossing pair of unit bounds, with one call sufficient at every radius. Decidability helps recognise the class at runtime. The mathematical implication can be stated for any predicate. Allow a store-dependent eventual threshold for future backends. The D4 example rules out promising full refutation for this solver.

Move to per-column extrema before making this routine work at every call. Counting pairs understates the current cost. Enumerating index pairs and repeatedly looking up `Γ[i]?` in a linked list can take cubic list traversal in the worst case, apart from coefficient scans and candidate allocation. Fold once over indexed atoms, preserving the extremal indices and signs. Account for table operations and certificate construction. Prove equivalence of **existence** of a checked closure, leaving tie-breaking free. Later propagate unit equalities with offsets for B4/B5, retaining a derivation in original atom coordinates for replay by `checkClose`. Revisit the preservation proof then. A three-atom contradiction may previously have caused a split.

**F5.** [K7](../Cleap/Tests/K7Rounds.lean#L244-L299) gives a real separation, exhaustive at every stage from 2 versus never exhaustive. Extract a symbolic traversal theorem parameterised by probe, pruning and leaf outcomes. A fixed finite term tree alone does not imply eventual equality of rounds once node and credit costs fit. Radius can still change an unresolved leaf into a witness, different models can be selected, and counters can vary. State precisely which observation stabilises and require stability of the solver observations it uses.

## P3 · The missing witness is shared

**Q24 and D41.** Close the free-root iteration and bound item. [PairIterates](../Cleap/Bridge/PairIterates.lean) establishes the scalar use case, including linked fields and bound 2. Keep product results and their `LawfulAlts` open. Adopt [partial derivations with total observations](../Cleap/Source/PairObs.lean#L86-L102) and [one valuation for both fields](../Cleap/Std/ProdJoint.lean#L41-L94). The reverse-order result concerns successful values. It does not justify swapping evaluation order in the presence of failure or divergence.

**F6. Change the proof plan.** Read the two obligations of [Completes](../KicsLean/Completeness.lean#L733-L751) separately.

* In `simulate`, a coherent satisfying valuation is **given**. Only one step is required. In the constructor case simulate the left field at the current map. If it requests a child, lift that child through the pair probe. If it yields a value, simulate the right at the very same map. After a child step search probes the pair again. Prove the probe and children equations, including demand and assumption cases, before attempting a union of maps. The interface does not ask for two terminal maps.
* In `has_instance`, a common valuation must be **constructed**. Two existential witnesses cannot simply be combined. [Agrees](../KicsLean/Agreement.lean#L551) relates semantic evaluations and does not guarantee successful decoding. Try a stronger field lemma giving an instance under a specified common, type-compatible completion of the map. The scalar normal-form proofs use `D.model`. Its ordinary nullary default cannot decode as a binary product.

Use this test before choosing the interface. Probe a raw pair with a numeric hole and a product hole at the **same** undecided root under the empty map. If both holes are returned as values, no one tree at that root decodes both as a natural and as a pair. This tests the proposed goodness invariant, without alleging that generated typed programs admit the term. Also test a single fresh product hole and a valid repeated scalar hole. The first needs a shaped default, the second must preserve sharing. Decide where to carry consistent root types and compatible map decisions. The existing class supplies no typing context to `has_instance`. A stronger `Good` must actually suffice for every map allowed by the class, or a typed variant is needed.

For a separate stability lemma, specify what is preserved. Resolving a hole to zero already changes the residual syntax. A map extension choosing a binary constructor for a numeric hole can satisfy the same tree valuation as the empty map while defeating numeric decoding. Require compatible reachable refinements or appropriate semantic success premises. Prove only the observational property a consumer needs.

**D42, L16 and F8–F9.** Use one owner registry with optional capabilities and validate every field required by each advertised profile, including Boolean unification monotonicity. Keep mixed match dependencies ordered by callees and check mutually dependent groups explicitly. Add `ApproxTrans` as a separate law, requiring it where used. Transitivity alone gives no antisymmetry. Distinct user bit types can own separate lifts. [Basic](../Cleap/Tests/Basic.lean#L33) already derives a lift for Lean's own `Bool` locally, so choose a canonical owner before another client does likewise.

Field arithmetic can reuse numeric lemmas after narrowing. There is still walk work. [The legality walk](../Cleap/Meta/Legal.lean#L89-L109) declines products. Supply product match and scope transport rules, key evidence and per-field demand evidence. Test a numeric field under an opened pair, then the same query through an alias.

## S5 · What makes the recursive example significant

[call5](../Cleap/Bridge/S5Call5.lean#L59-L102) rules out a misleading success criterion. A result `4m` requires fuel `n > m`. Every observation is covered even though no single program fuel suffices. Moving the free choice inside the copies admits 2. Keep that mutant alongside the positive theorem. A transformation that adds 2 could still pass a test asking only whether every intended multiple of four occurs.

**Q26. Adopt the route with its actual scope.** [covered_of_cmpF](../Cleap/Bridge/S5Guard.lean#L109-L131) consumes a refining program over the particular lifted natural type, `NatOnly`, a supplied `CmpF` proof and all-fuel goodness, typing, pathwise keys, legality and branching. Generated Boolean demand evidence does not automatically extend this theorem to mixed contexts. The next generator should emit a Lean derivation against the independently read source and actual lifted term. Start with choice, guard and the recursive let in these examples. Keep environment support, freshness, disjoint choices and sharing obligations visible. Fail at the unsupported subterm. Generate or separately supply the reverse soundness proof for excluding extra results.

The guarded `call6` and its impossible-guard variant separate constrained discovery from the plain empty-log alternative. Preserve `call6U_only_zero` as a negative test. When two paths can yield zero, scalar coverage alone cannot establish which paths were explored. Require a branch premise only for a claim about that path. One bookkeeping correction to S5 §1 is visible in [the pinned records](../Cleap/Bridge/S5Guard.lean#L299-L329). There is a proof of `predQ_covered`, but the displayed `predQ` record has no covered row. Register it or correct the report. Count proved, generated and registered separately.

**D41, F1–F2.** Keep the three discovery statements independent. [KeyS](../KicsLean/KeyShape.lean) has the right distinction between shared posts in a frame, fresh disjoint regions in sequence, and exclusive alternatives under a selecting decision. A global uniqueness test would reject legitimate sharing and alternatives. The theorem is pathwise at each fuel. It gives no licence to reuse a key-indexed cache across runs without a separate identity law. Keep Q20 unchanged. Width two in these examples bounds local alternatives, leaving depth and total work open.

**D39 and D41, F3–F4.** Give atoms substantive scope and type clauses. Defer removing the separate legality proof. [The present derivation](../KicsLean/Derive.lean#L749-L811) uses absence of assumptions to maintain absence of aliases. A static type for a field does not establish that its parent has been opened on the posting branch. Preserve T6's checked root premise only with its fuel-independence justification.

Read scope and admission through canonical representatives, proving that lookup terminates, preserves types and respects the valuation. Aliasing a parent locates an existing constructor decision. It cannot create one. Keep the raw payload used for key consistency stable. Prove that interpreting it in the store preserves the meaning of earlier posts when representatives change. Check duplicate elimination, column order and certificate replay together. A solver substitution for K3 cannot establish this branch invariant.

Test two aliased parents with only one opened. Post through the other field, reverse the alias orientation, and compare posting before and after aliasing where legal. Include an unopened negative control and a shared repeated post. Compare represented assignments projected to the public roots, allowing internal column renaming. Then repeat with a numeric product field. This is the most useful integration test between S5 and P3.

## Suggested order of work

1. Tighten B3's public statements and pin negative examples for spurious outputs, vacuous lists and starved schedules. Correct the S5 registration discrepancy.
2. Reproduce `call5` and `call6` with generated correspondence. Require the sharing mutant to fail the relevant source-soundness check. This is the strongest near-term measure of progress toward a verified transformation.
3. Independently prove K3's local solver refinement, optimise extrema and migrate the reference schedule explicitly.
4. Prototype the product common-model lemma and the alias posting invariant before extending all the generators. Let the hypotheses those proofs actually need determine the next interface changes.
