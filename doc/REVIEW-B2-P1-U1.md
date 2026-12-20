# CLeaP design review of B2, P1 and U1

17 December 2026 · [Reviewed main at f9405dd](https://github.com/trbarbour/cleap/tree/f9405ddcfd329715983994458a4cfd3bf597b42f) · [Previous review](REVIEW-107-116.md)

**U1 closes the gap between a fixed term and an actual run. The next milestone should be discovery of a specified source answer, including its correlations.** A run can find a witness for a branch without ever printing a particular solution represented by that branch. This distinction should govern the wording of Q26, the interface for capsules and the next acceptance test.

I reviewed the merged work in #117 and #119–123, including the design round in #120, against [DESIGN](DESIGN.md), the reports and the Lean declarations. [CI passed on this revision](https://github.com/trbarbour/cleap/actions/runs/50202695506). I did not rerun Lean locally. Proof plans and proposed tests below are recommendations.

| Work | What clients can rely on | Remaining boundary |
| --- | --- | --- |
| [B2](reports/REPORT-B2.md), #121–122 | Registration distinguishes absent metadata from binding. The reader handles supported ordinary calls with sharing. | An accepted reading still needs a correspondence proof. A fuel-dependent argument poses a new composition problem. |
| [P1](reports/REPORT-P1.md), #117 and #119 completing P1.3–4 | Pair scrutinees can be typed. The T6 proof observes two numbers under one valuation and rejects a mutant with identical projections. | There is no general semantics for generated product results. A free pair can be typed without having a conservation proof. |
| [U1](reports/REPORT-U1-run.md), #123 | Under stated hypotheses, one threshold works as program fuel grows. A returned model agrees with a valuation instantiating the candidate. | The generated example still assumes a branching bound. A successful source observation must be connected to a finite, admissible search path. |

## 1. U1 and the meaning of discovery

### Adopt the indexed runner and keep both tags

Adopt U1 proposals 1, 2 and 5 for D40, L19 and I3. [ISchedule](../KicsLean/IndexedRounds.lean#L41-L100) puts solver selection at the right boundary. Its constant case recovers the old runner. An index identifies a configuration relative to a schedule. Fuel identifies the program approximation in the presence claim. Preserve both in exported entries and identify the schedule when replay matters. A fixed reference radius cannot be rescued by more credit for a store whose only model lies outside that box. Other fixed solvers can still satisfy their own progress laws.

[The run theorems](../KicsLean/IndexedRounds.lean#L319-L390) preserve one derivation through refinement. Without stopping, the stream includes a witness for that branch at every sufficiently late scheduled round. With stopping, an earlier exhaustive snapshot may cover the solution. The latter needs goodness and typing at every fuel. Keep the two conclusions distinct. An early stop cannot promise a later event.

[Z7](../Cleap/Tests/RunGenerated.lean#L148-L167) is a convincing integration test. The recursive sibling consumes real work. The first witness is at stage 5, and the evaluated rounds remain unexhausted. Its theorem still takes the uniform binary bound. Also, [the holding valuation](../Cleap/Tests/RunGenerated.lean#L84-L108) is obtained from a concrete successful search. That is a legitimate proof of persistence, but a poor template for proving discovery from source semantics. For the next example, start with a source derivation and use no prior successful run.

### Q26 should specify coverage of a solution

For every total source observation in the advertised fragment, require eventual production of a candidate whose relation contains that observation under **one** coherent, well-typed valuation. For the fragment with guaranteed witnessing, require the candidate also to carry a checked witness. Allow the witness valuation to differ from the valuation exhibiting coverage. Preserve the exhaustive-snapshot alternative.

Consider a residual constraint allowing both 0 and 1. A solver returning 0 on every round can witness a candidate that covers 1. It has not enumerated 1. If clients need enumeration of all ground models, give it a separate fairness specification. No change to the reference schedule alone establishes it.

**Use T6 as the next acceptance test.** Start independently from each of `(1,0)` and `(2,1)`. Prove that a scheduled candidate covers each pair, allowing a single candidate to cover both. Require the returned model to certify a consistent instance and reject `(2,0)`. A test that inspects only the returned model could reject a correct residual answer. A test that inspects only the two projections would accept the existing mutant.

The proof has three separable steps.

1. Use the existing joint pairing to get a fuel and valuation with successful semantics. Retain the observation of the first coordinate explicitly. [CmpF](../Cleap/Bridge/PairCompleteF.lean#L72-L98) supplies coverage by a target approximation. Its conclusion contains no search path.
2. Turn semantic success into a finite joint derivation. [covers_step](../KicsLean/BranchSearch.lean#L639-L687) offers a value, a holding child **or refusal**. Prove that demanded posts have live numeric references and that reusing a key preserves its payload. Then prove well-founded progress along the selected path, for example by accounting for the finite demands of the successful evaluation, including posts and binding decisions. Excluding refusal alone does not exclude an infinite sequence of children. Reuse `branch_instance` at the leaf.
3. Apply U1 after discharging the branching and store premises below. Include a separate empty-log case. A query classified joint can take an atom-free alternative, whereas N3–N5 require a nonempty log. Test a choice between a plain value and a constrained computation. Classifying the whole query as joint must not cost the plain answer its guarantee.

### I9 and D12 · Prove store construction first

I expect **every valid branch of the current signature to admit the exact store for its own log columns**. This is a conjecture about construction, even for unsatisfiable branches. It makes no claim about arbitrary lists of columns. I would attempt the following proof before introducing a new normal outcome for users.

- [Branch.Valid](../KicsLean/Branch.lean#L54-L72) gives scope and numeric sorts for logged references. [AtomLog.cols](../KicsLean/AtomTheory.lean#L200-L220) removes repetitions. These facts discharge the initial variable checks.
- By [compatibility](../KicsLean/Sorts.lean#L174-L192), following an alias preserves the numeric sort. A numeric constructor is zero or successor, and the successor's field is numeric. Induct along [chainF](../KicsLean/ExactStore.lean#L42-L73) to type the interned IDs.
- Prove closure of the visited set. For a map of length `N`, a chain takes at most `N + 1` recorded positions. If the last position of a full-length chain still has an outgoing edge, all `N + 1` positions have map entries. Two positions must coincide. Since lookup is deterministic, the next ID has already appeared. Equivalently, prove by induction that each fresh outgoing position consumes a previously unused map key. This argument needs neither acyclicity nor a model. Transfer membership through deduplication to [entryOK and exactOK](../KicsLean/ExactStore.lean#L138-L176).

**The model premise is easier and can be removed now in a corollary.** A joint derivation already supplies a holding valuation at the leaf. Given the constructed store `E`, take `ρ = envAt σ E.cols`. [closed_no_truth](../KicsLean/AtomTheory.lean#L258-L270) already builds the needed proof of `Models ρ (E.atoms ++ b.log.toAtoms)` immediately before deriving a contradiction. Factor out that positive lemma using `AtomLog.true_iff`, `exactStore_sound` and agreement on listed columns. Retain the parameterised theorem for clients with a smaller model and hence a better radius bound.

Keep a defensive reason for store construction failure at unchecked boundaries. A refused post has no successor. An unresolved leaf exists and lacks a witness. Once construction is proved for valid branches, failure there signals an invariant violation. The pair-typed fixture in Z3 exercises refusal and a separate direct label call. It does not demonstrate a reachable unresolved store build.

### Q20 and the generator · Establish the binary case first

Adopt U1 proposals 3 and 6. Generate a proof bounding the length of every alternative list a probe can request, including those produced by narrowing, continuations and callees. [bchildren](../KicsLean/BranchSearch.lean#L87-L94) otherwise has at most one child. Prove a generic implication to [BBranching](../KicsLean/LocalDiscovery.lean#L162-L166) once. This predicate quantifies over **all** branches. A proof restricted to valid reachable maps requires a corresponding change in the consumer theorem.

Use 2 for Z7 and prove `z7_run` without its remaining argument. For recursive groups, carry the same bound through the induction on fuel. For future abstract callees, accept a supplied bound as evidence. The relevant quantity is the number of alternatives, independent of the number of fields per constructor.

A useful later weakening is a uniform bound on nodes through the derivation depth across refinements, together with the split bounds on that path. One bound per fuel, with no control on its growth, is insufficient. A cut at an earlier fuel can reveal a large sibling subtree. Monotonicity preserves the known path but gives no numerical bound on the newly revealed work. Avoid an implicit classical argument that every presently cut node either eventually opens or never opens.

Emit the transported `LawfulBProbe` instance under the same assumptions used in [the hand proof](../Cleap/Tests/RunGenerated.lean#L40-L65). For P1 F10 and U1 F7 implement the actual lifted wrapper rule, reducing `toRef (ofRef …)` before applying [linAtom_typed](../KicsLean/AtomGuard.lean#L342-L355). Test Z7, T6, `twoGuards` and `gq`, retaining one deliberately hand-proved fixture. This is an implementation obligation under D39, not a new language principle. Typing the Boolean result alone does not prove freedom from refusals.

### D36 · A certificate for one point and a relation for projection

Adopt proposal 4. [ModelCert and N6](../KicsLean/IndexedRounds.lean#L405-L466) close the earlier one-round gap. For a stream entry, follow [searchIStages_present](../KicsLean/IndexedRounds.lean#L211-L224) using `searchP_witnessed_model` and then `searchP_sound` with the **same** valuation. Combining two independent existentials about a candidate could choose different instances. Give the empty log its direct `m = []` case.

Two details matter for a capsule.

- Log columns are the variables a guard mentions. A user's public variables can omit some of these and include others. Define the ordered output explicitly. For listed IDs use [envOf](../KicsLean/Linear.lean#L277-L281), which defaults missing entries to zero. Zipping the raw list with IDs can silently truncate it. Test reordered columns, a private log variable and a valid omitted trailing zero.
- To show one substitution, a certificate for one compatible point suffices. To export a reusable residual answer, prove that a public assignment satisfies the capsule **iff** it extends to a single valuation satisfying the original map, log and result. N6 supports the first task. The second needs both directions of existential projection. Hiding a private column by deleting constraints mentioning it can lose a public correlation.

## 2. P1 and products

**D28, S1 and S5.** Accept the separation of typing, scope and liveness. Typing constrains the sort, scope justifies an access along a path, and liveness relates that path to a particular valuation. Keep liveness internal to repair. [TypedScoped](../KicsLean/ScopedRepair.lean#L519-L543) is the appropriate bundle for conservation. [Branch.Valid](../KicsLean/Branch.lean#L54-L64) already combines the state obligations. Retain the stricter parent-opening rule. The consistent alias example shows that scope is sufficient, but weakening it now would require a proof that opening evidence survives every alias merge.

**Q21.** Adopt live-field typing for the semantic proof, with a qualification for execution. The solver has no completed valuation when it must decide whether a post is admissible. Compute a child sort from the parent's established constructor in the branch. Prove that all holding valuations agree with that sort and that compatible extensions preserve it. Before a constructor is known, defer or narrow. Never guess a sort from one prospective model. Disjoint child numbering makes lookup simpler but still needs evidence that the field exists under the chosen constructor. Prefer the path-sensitive design unless a prototype demonstrates a stronger benefit. Test field zero of a natural alternative versus a Boolean alternative, including aliases made before and after choosing the parent.

**Q24 and P1.5.** Record three capabilities separately. Pair scrutinees and arguments have a typing table. [firstFree](../Cleap/Bridge/PairTypingTests.lean) already has typing for a free pair root returning a scalar. It lacks conservation. Pair-valued results still need semantics and the associated instances. For scalar results, first try `Completes.good_scoped` wherever goodness is available and a direct scope proof elsewhere. Full product connection is a sensible long-term goal, but should not become a prerequisite for every use of a product.

**Resolve module ownership before widening product support.** P1 F8 reports that two modules independently deriving `Prod.L` cannot be imported together. Moving the table beside the lift prevents a second table for one lift, yet leaves two owners of the lift itself. Put the standard product lift and its table in one canonical importable module. Have clients import it and instantiate field evidence locally. Test a diamond of two downstream modules with a common owner, then a third importing both. Keep a diagnostic for duplicate independent derivations. This matters for separate compilation even if each example passes alone.

**D39.** Keep `cleap.typing` as a generation switch. Disabling it supplies no evidence. A query may intentionally remain untyped and lose the corresponding capability, as the negative fixture does. When a hand proof is supplied, check its fixed statement and include its dependencies. Distinguish disabled, unsupported and proved by hand in diagnostics. I would amend the proposal's “only” accordingly.

**F11 and the limits of JointOn.** [T6](../Cleap/Bridge/T6Joint.lean#L97-L114) combines one decoded natural ID with the scalar result. [Its pairing](../Cleap/Bridge/T6Joint.lean#L243-L258) is genuine evidence about a joint observation. The pair-valued source specification is explicitly constructed. The lifted program still returns a scalar.

For [kxT](../Cleap/Bridge/SumToOpen.lean#L300-L315), the choice ID selects an alternative. Decoding that ID as a natural does not recover the chosen value 1 or 2. Observe the shared target expression for `k` and the result of the call under the same valuation, or prove a local lemma mapping the chosen alternative to its payload. Test exchanging the two alternatives while preserving the answer relation. This catches an accidental dependence on branch numbering. Generalise the observation if needed and keep the five-pair and independent-choice controls. Reserve the claim of product-result correspondence for an actual product semantics.

## 3. B2 and compositional calls

**D32 and L15.** Adopt the revised diagnostics and record supported ordinary calls in L15. [Registration](../Cleap/Meta/Capability.lean#L241-L260) now refuses missing readings for the query's own claims and retains the explicit specification route. Keep two readings. Absence of metadata is a fact about evidence, independent of program meaning. Say that the normal successful lifting path records a reading for each query. The inventory in F1 is a useful regression check, not a Lean proof about every future elaborator. If reports must be reproducible across imports, capture the reason and callee when classifying the group. Reconstructing it at display time is adequate for an advisory message.

**D34.** Adopt [the let-chain reading](../Cleap/Bridge/Extract.lean#L400-L443) for supported saturated first-order calls. Keep the restrictions on function, implicit and instance parameters. Each argument is bound once in order. The source permits bottom for an unused argument. [The mutants and ignored failure](../Cleap/Bridge/CallReading.lean#L342-L420) distinguish argument exchange, duplication and accidental strictness. Describe those as tests of the rule. A general preservation claim still needs the open correspondence and its premises for the actual call.

Keep `NoAtom`, `DecOK` for demanded holes, support, freshness and typing attached to the rules that use them. In particular, do not impose the unification restrictions of `sumTo` on every call. A joint unification rule should account for the atoms demanded by the operands and their shared keys before removing `NoAtom`. A useful test passes an atom-bearing computation first to a function that ignores it, then to one that demands it twice.

**F4 deserves a stronger statement than “take the maximum fuel”.** [CmpF.let_](../Cleap/Bridge/PairChecked.lean#L291-L303) fixes the bound target while the body chooses its fuel. Suppose the bound computation is `A i` and the body is `B j (A i)`. Completeness may give one fuel `i` for the argument and then another `j` for the body. Execution at fuel `k` uses `B k (A k)`. Monotonicity in the body's own fuel alone only gets as far as `B k (A i)`.

Require a comparison carrying the result from `B j (A i)` to `B k (A k)` for `k ≥ i,j`, allowing for any actual fuel decrement in the lift. Prove it from monotonicity in the argument and fuel where convenient. A direct comparison on the chosen valuation can suffice. Keep support for the bound target protected while the body extends the assignment. Check that larger approximations do not capture roots allocated by the body. Uniform disjoint support is an easy first sufficient condition. If it is too strong for allocating recursion, use supply separation and state precisely which earlier observations remain stable.

Add the rule alongside the existing cheaper lemma. Return to `add a (add b b)` as the first test. [The aff example](../Cleap/Bridge/CallReading.lean#L42-L57) exercises argument order but avoids the nested fuel dependency. Also test a later approximation that exposes an extra choice and a body that never forces its argument. These target the two ways a generalised rule could accidentally lose sharing or impose strictness.

## Recommended order

1. Update the current status in DESIGN. Retire the superseded open statements in L19, D32 and D34. Record U1's hypotheses, the three product capabilities and the exact scope of N6. Keep historical claims dated.
2. Extract the holding-branch model lemma, prove exact store construction for valid branches, and discharge Z7's binary bound. Generate atom typing and the transported branch-probe law.
3. Prove Q26 for T6 and the mixed empty-log example, including refusal freedom and finite progress. Lift the certificate to stream entries. This is the main semantic milestone.
4. Establish shared ownership of the product lift before widening its use. Develop the refining let rule against the nested recursion example. Use the resulting evidence to expand the fragment covered by Q26.

The proposed public guarantee has two parts. Every supported source solution is eventually represented, and every displayed substitution is justified under one valuation. These are different directions of correctness. Neither requires enumerating every point of an infinite relation.
