# CLeaP design review after #54 · Decisions for C3

16 December 2026 · [Reviewed revision 8115a2e](https://github.com/trbarbour/cleap/tree/8115a2e2128b717f4d5e6edc59109b902f477317) · #55–61 and the revised #47, which merged after #54

**Proceed with C3, using a separate branch record.** The strongest reason is a theorem already in the repository. Every well-scoped decision map has a model. A perfectly well-formed arithmetic store can be inconsistent, and the solver can legitimately return unknown on it. Preserving the distinction lets C3 reuse the existing model construction and keeps the new proof obligations visible.

I consider the earlier objections to merging #47 resolved for its supported fragment. C1b also fixes the false confirmation reported in [the previous review](REVIEW-39-53.md). I would address two issues before extending the public capsule interface to constrained computations. The present representation exposes multiplicity to Lean clients, and a hole-free result tree alone cannot establish that a source computation used no variables.

## Decision on [REVIEW-C3](REVIEW-C3.md)

| Question | Recommendation | First implementation |
| --- | --- | --- |
| 1. Payload | **(a)** for the first theory | A concrete linear integer atom with explicit ID references, restricted initially to Peano-sorted data. Isolate the interpretation behind laws for renaming, satisfaction and checking. |
| 2. Storage | **(a)**, the D13 branch record | Keep the binding map and a persistent, path-local log of demanded atoms. Give guard occurrences their own key type. |
| 3. Solver timing | **(c)** as the target, implement **(a)** first | Establish a leaf-only reference implementation, then add cheap certified refutations at guards. A full check may still be needed at a successful leaf. |
| 4. Unknown | **(a)** with a qualification | Retain the branch and its obligations. Set the final undecided flag for surviving unresolved obligations. An inconclusive early check need not affect the final result. |
| 5. Meaning | Adopt joint satisfaction at the **branch** level | One sorted, coherent valuation satisfies every binding, every demanded atom and the value. Retain the existing meaning of map satisfaction. |
| 6. Surface | **(b)** first | A checked, explicit atom form for a small operand grammar. Defer overloading ordinary comparisons until the source rules and translation evidence exist. |

### Why putting atoms in the map changes the mathematics

[`DecisionMap.WellScoped`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/WellScoped.lean#L25-L42) concerns scope, unique keys and acyclicity. [`model_spec` and `exists_model`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Unification.lean#L129-L167) turn this structural property into a coherent model. Consider distinct guard keys with the following two atoms over one natural root.

```text
g₀  asserts  x = 0
g₁  asserts  x = 1
```

Both atoms are well sorted. Neither introduces an alias cycle. A solver with zero allowance must be able to retain both. If map satisfaction includes both atoms and well-scopedness keeps its present structural meaning, the conclusion of `exists_model` is false. Even the single constraint `x = 1` breaks the particular default construction that assigns zero to an unconstrained natural. Adding satisfiability to well-scopedness would instead make it impossible to establish the invariant for an unresolved child.

This also matters to the **new** proof. [`exactStore_complete`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/ExactStore.lean#L586-L594) pins the model's numbers and invokes `exists_model` on the extended binding map. With atoms mixed in, one would have to discharge theory satisfaction at the point where the proof currently obtains its structural model. The proposed saving in unchanged function types conceals a large change to the theorem premises.

There is a second independent problem. [`Completes.has_instance`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Completeness.lean#L740-L748) promises an instance for every successful probe of a good term under a well-scoped map. A candidate value under the two atoms above cannot have one. Preserve this guarantee for binding-only search. For C3 distinguish **coverage of candidates**, **soundness of their instances**, and **existence of an instance for each witnessed result**. An unresolved candidate may denote the empty relation. It can still safely participate in a coverage theorem.

An implementation may physically pack everything into one structure. The proof interface still needs a binding projection with its old laws, an independent log and a joint satisfaction relation. This is the D13 design in substance.

### Applying L23 to C3 and earlier decisions

[Architectural integrity (L23)](ARCHITECTURE.md#9-architectural-integrity) asks us to set aside the cost of changing today's search code. **If we were designing CLeaP from scratch today, knowing what we know about unification, sorted valuations, constraint solving and search, what would we put in a branch?**

Even without a single existing Lean theorem, I would want to construct a valuation for the structural bindings and separately ask whether any such valuation satisfies the outstanding obligations. Adding an assertion can eliminate the last solution without making a single binding malformed. That is why I would choose **2(a)**. A unique guard key answers where to find an assertion. It tells us nothing about whether the assertions can hold together.

The best case for **2(b)** is that one persistent index could support lookup and replay for both kinds of entries. If measurements warrant that implementation, require projections with the same laws as the two components above. Keeping the types of `probe` and `bfs` unchanged is a migration benefit. It cannot decide what their correctness theorems should mean. Likewise, **2(c)** could reconstruct the conjunction at a leaf, but a solver asked to prune earlier needs access to the prefix of demanded assertions.

Apply the same test retrospectively to the decisions C3 touches.

| Decision | What we now know | Judgement |
| --- | --- | --- |
| D13, ownership | An unresolved branch can be structurally valid and have no model. The search must retain the assertions even if the solver has no budget. | **Retain** search ownership and the map/log separation. Derive any solver cache from that state. |
| D23, reporting | Replaying a binding path sufficed for binding-only rounds. Equal binding maps can accompany different residuals, and a later round can establish a witness for a previously unresolved candidate. | **Retain** the binding-only theorem. **Revise** any proposed reuse of its suppression rule for C3. Start with self-contained rounds and prove coverage before suppressing anything across rounds. |
| D36, evidence | A model of a relaxation may fail to lift. Moving the atoms into the search leaves that counterexample intact. | **Retain** the joint witness requirement. Check one valuation against the bindings, demanded atoms and result together. |

Stage the implementation by first comparing leaf checking on the new branch with the query-level reference where both express the same constraints. Add early closure once the checker can justify it. This sequence reduces migration risk while fixing the intended meaning from the outset.

### A minimal branch and its invariants

Use the following as a specification sketch. The dimensions are deliberately separate.

```text
Branch     = (bindings, asserted)
asserted   = finite map from GuardKey to Atom
Valid Γ b  = well-scoped bindings, sort-compatible decisions,
             well-scoped and well-sorted atom references, consistent guard keys
Holds Γ σ b = coherent σ ∧ sorted Γ σ ∧ σ satisfies b.bindings
              ∧ every atom in b.asserted holds under σ
```

Validity is preserved by transitions. Satisfiability is a separate question. Keep solver allowance, caches and scheduling data outside the logical identity of a branch. Derive the first exact store afresh from current bindings and all live references. Optimise incrementally after proving equivalence to rebuilding. A later alias or constructor decision can invalidate an earlier model even when the atom log is unchanged.

* **Guard identity.** Today [the probe cases](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Search.lean#L260-L271) discard the guard ID and [the scope rule](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Meaning.lean#L350-L362) does not establish its uniqueness. Preserve it at the point of demand. A replay or a pulled copy with the same key and payload is idempotent on that path. Distinct occurrences may assert identical atoms. Prove that the same key cannot denote incompatible payloads on one path, or diagnose an invalid translation. Never silently skip a different payload or treat a key collision as mathematical failure. Siblings inherit persistent state, with no writes back into each other.
* **Meaning.** Interpret the atom directly under the valuation. Decode each referenced natural, then evaluate the linear expression. State the decoding obligation explicitly. [Coherence](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Meaning.lean#L98-L104) by itself does not imply that a tree decodes as a number. The exact-store algorithm implements this meaning. Keeping it out of the definition of truth makes an independent correctness test possible.
* **Columns.** Keep program IDs in the source log. Translate them to dense solver columns using a checked table, hiding private columns existentially. For example, two occurrences of `x` in `x+x` must contribute twice to one column. Reject malformed references before evaluation. Check child scope against the current parent decision as well as [its field sort](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Sorts.lean#L149-L162). A successor field of a root fixed to zero is not live.
* **Result scope.** [`CResult`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Constrained.lean#L311-L324) stores one query-wide atom list. With internal guards the left answer may require `x = 0` and the right answer `x = 1`. Keep the path log on **each answer**. Conjoining both logs globally loses both solutions. Discarding the logs admits spurious ones.

For the first version, a probe aware of the branch can request that search post a missing guard, then resume by re-probing under the extended branch. This is close to the existing [`assume` child](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Search.lean#L484-L501). Only demanded guards may post. A scan of the entire term would enforce constraints in unused arguments and unselected alternatives. Give fresh posting a progress lemma so replay cannot post the same guard indefinitely. Keep the existing binding-only entry point and establish agreement on its fragment, including flags at equal budgets if the step counts are unchanged.

### When to check and when to say “undecided”

A cheap check at a guard has one immediately useful effect. A certified contradiction prunes its descendants. A tentative model cannot justify choosing a binding. For example, a model of `x ≥ 0` may give zero, although a later guard requires one. Retain the full region and revalidate any cached witness after strengthening. Initially keep solver splits inside the checked driver. A solver partition is a proof technique and creates no extra source choice events.

Distinguish these outcomes in the transition rules.

| After an inconclusive early check | Final treatment |
| --- | --- |
| The continuation fails independently | No surviving answer or obligation on that path |
| A subsequent binding yields a checked contradiction | Close that path |
| A joint witness is found at the leaf | Report the residual region with evidence of presence |
| A candidate survives without a joint witness | Retain the candidate, set `undecided`, withhold any presence claim based on it |
| The computation stops on a resource limit | Preserve the applicable cut flags and account for any suspended obligations |

In particular, a guarded `failed` can be exhaustively empty even if the first solver call returned unknown. A sticky flag set at the guard would make a future `isEmpty` unnecessarily inconclusive. Conversely, a witness for one branch can justify a separate existential yes while a sibling remains unresolved. D24 still withholds the complete collection.

[`solveW`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Solver.lean#L64-L85) shares one allowance between solver children **within a call**. Calling it afresh with the original allowance at each guard defeats that bound. Thread the remaining credit through propagation and explicitly allocate it at search forks. Define the unit as a solver invocation and measure certificate size, store construction and work inside an invocation separately. Reserve some credit for final checks. Give the fair schedule an increasing solver allowance and state any progress assumption about the solver. A solver always returning unknown is sound and defeats unconditional eventual decision.

### Accumulation is an additional design decision

[`searchRounds`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Search.lean#L547-L555) suppresses a later answer with the same decision map. [The existing proof](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Accumulated.lean#L33-L53) relies on equal map satisfaction. C3 must address both the represented region and the strength of its evidence.

1. Equal bindings can accompany different residual obligations. Require equivalent logs as well, or prove that equal bindings force equal obligations in the precise fragment being accumulated. Keep both regions on uncertainty. Structural equality of normalised logs is a sufficient initial test.
2. The **same** region may appear unresolved at round one and witnessed at round two. Keeping the first record while copying the second round's flags can report exhaustion with a stale unresolved answer. A later checked refutation poses the dual problem. Reconcile the retained entries and flags together.

For the first implementation, return a self-contained snapshot for each constrained round. When a round is exhaustive and resolved, publish its snapshot with a coverage proof. If incremental reporting is needed, keep a separate stream of established witnesses. Add cross-round deduplication only after proving that updates preserve coverage and that every published positive claim retains its witness.

### Surface and extensibility

Start with integer coefficients, constants and named variables of the supported sort. An explicit `atom!` form is a request to construct a relation. Specify its own elaboration and inspect the resolved operands. Ordinary Lean `≤` may be user-defined, and ordinary rigid evaluation can force enumeration first. Keep unsupported expressions as diagnostics. Do not silently change their meaning. An explicit surface still needs an elaboration path from local binders to IDs. The first theorem can operate on hand-built guards before any syntax is added.

A closed payload is a good pilot. L12 eventually asks that adding a theory leave the search unchanged. Keep theory-specific case analysis inside a small module from the start. Later, a registry can use a checked decoder with a correctness contract. An unknown tag must never count as a checked contradiction. Defer the open registry until a second theory demonstrates which operations really need to be shared.

## Review of the merged changes

### #55 and the revised #47 — demand and the meaning of a claim

[The revised lift](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/Cleap/Meta/Lift.lean#L657-L716) checks the predicate syntax before unfolding and selects the condition-first combinator when only one argument is needed. [The regressions](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/Cleap/Tests/Precondition.lean#L178-L215) now require exhaustive emptiness for `zeroDivisor` at fuels 0, 1 and 4 and a targeted refusal for `hiddenDemand`. The [rigid laws](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/RigidCond.lean#L129-L189) state their fuel hypotheses. Keep those qualifications. I would defer an extra exact-demand class until a client needs it.

For the next source rule, specify the triggering arguments **in order** and the rule that remaining arguments are demanded only in the successful branch. Input occurrence in a predicate is a syntactic contract for the supported fragment. An arbitrary user predicate can mention two values but ignore one, or inspect them in reverse order. Add a test where the callee takes `a,b` but its condition mentions `b,a` with one failure and one free variable. Document which order governs the flags before broadening the accepted grammar.

#55's [S3 brief](TASK-S3.md) tackles the registration problem correctly. It is still a brief at this revision. [`statementOf .source`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/Cleap/Meta/Capability.lean#L124-L133) still fixes only the program. Mark D32's stronger registration rule as pending until the negative fixtures run. In addition to injectivity and coverage of total source values, require that encoding every ordinary result yields a **total** source value. Test that the encoding preserves constructor meaning. A permutation of the two bits is a bijection and can still misread a particular constructor.

### #56–57 — C1b repairs the earlier false positive

The label split, [tests for the successor and alias contradictions](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/Cleap/Tests/ExactStore.lean#L72-L105), refusal of out-of-range columns, and cap on fallback labels address the earlier failure. [`exactStore_law`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/ExactStore.lean#L630-L641) and [`witnessedX_sound`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/ExactStore.lean#L778-L821) discharge different obligations. The former proves existence equivalence for the binding map and named natural variables. The latter also obtains an instance of the actual answer for a witnessed label. Neither statement universally supplies `Sorted Γ σ`. W7's check of the relevant columns and a global sort theorem play different roles.

**A shorter route to the open X3b obligation.** Try proving existence for the already returned value before proving that the original program re-probes successfully under every refinement.

1. From the original typed probe under a compatible map, obtain `ValTyped Γ a` using [`SortedTerm.probe_value`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/SortedSearch.lean#L54-L71).
2. Show that pinning the checked exact-store model preserves compatibility as well as scope. Each fresh numeric chain needs its field-sort lemma.
3. Apply [`smodel_spec`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/SortedModel.lean#L209-L214) to the pinned map. Use `pinned_env` to recover agreement with the numbers and `SortedTerm.sem_value` to interpret **the original answer** under that same valuation.
4. Transfer satisfaction back to the original map and use agreement if a program-level conclusion is required.

This is a proposed proof route for typed answers. It needs the per-answer typing premise and compatibility proof. It can justify a typed witness constructor that uses the pinned model directly. The present [`labelExact`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/ExactStore.lean#L665-L669) still explicitly calls `hasValue`. Proving that *this implementation* always selects `witnessed` requires the additional re-probe law or a change to the implementation. Keep the runtime check until one of those steps is proved.

The empty-schedule fix in [Fair.lean](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Fair.lean#L86-L89) closes the previous false-exhaustion edge case. Update D14's status text about duplicating budget across solver children. It describes the earlier implementation, though the separate question of budget across calls remains open.

### #58–59 — two limits to the count restriction

The membership and emptiness theorems are valuable. [Decided capsules agree on membership across budgets](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Capsule.lean#L295-L308), while [stability of the accumulated list](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/CapsuleCount.lean#L407-L419) varies fuel at **fixed** budget. Right-commuting accumulator steps are a good choice for permutation-independent folds. Preserve these results. I see two distinct limits to the stronger reading of D33.

**1. Ordinary Lean can observe multiplicity through the set-level result.** [`Bag` is a public definition](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Capsule.lean#L29-L50) reducing to lists modulo permutation. Length respects permutation. A client can therefore define the following eliminator without touching [the private constructor](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/CapsuleCount.lean#L114-L128). This is a proposed Lean regression.

```lean
def visibleSize {β : Type} (b : KicsLean.Bag β) : Nat :=
  Quotient.lift (fun xs : List β => xs.length)
    (fun _ _ h => List.Perm.length_eq h) b
```

[`Capsule.decided`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Capsule.lean#L133-L154) supplies exactly that bag. In particular, apply the eliminator to the result for `zero1`, which [decides at the set level](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/Cleap/Tests/Capsule.lean#L44-L49) and [fails the count gate](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/Cleap/Tests/CapsuleCount.lean#L177-L183). This affects claims of abstraction for Lean clients. It does not falsify any membership theorem. If the restriction concerns only the future CLeaP surface, state that narrower boundary explicitly.

For a type-enforced set interface use lists quotiented by **same members** for the ordinary result. Build the counted bag from an internal ground list on the eligible path, then forget counts by mapping the permutation quotient to the membership quotient. Prove the forgetful map commutes with evaluation. A length function cannot descend to the membership quotient because `[0]` and `[0,0]` must be equal there.

**2. Absence of holes after evaluation does not imply absence of source variables.** [`VarFree`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/CapsuleCount.lean#L169-L198) checks every run for holes and guards. [`Bool.L.narrow`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Core.lean#L180-L185) turns a data hole into an ordinary-looking two-way choice. Consider a free Boolean inspected by a case whose two arms both return numeric zero. The target shape `Bool.L.narrow i (fun _ => N.L.zero)` contains a choice, two zeros and failure for out-of-range arms. All are allowed by `N.L.NoVar`. Fuel cuts are allowed too. A test rejecting a remaining guard does not exercise this case.

Pin that target example and the corresponding generated query. For the literal no-variable policy, require a source certificate excluding fresh variables through callees and captured arguments, or prove a provenance invariant distinguishing program choices from data narrowing. [`Site.data` and `Site.branch`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Sorts.lean#L144-L165) already give a vocabulary for the latter. Excluding all source variables and excluding only demanded narrowing are different policies. Decide explicitly how an unused `free` is treated. Keep counts away from solver splits until source traces settle Q22.

### #60 — parallel semantics and operational cost

[`parSearchAt_agrees`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Parallel.lean#L725-L738) requires both runs to finish without a budget cut. [`Real`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Parallel.lean#L741-L744) says each answer is a successful probe under its reported map. Extend the arbitrary-budget theorem with reachable, well-scoped, compatible branches before using it as evidence for constrained witnesses. A successful probe alone does not supply those premises.

The deterministic split and [lopsided-tree test](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/Cleap/Tests/Parallel.lean#L117-L124) are good controls. There is a cost distinction worth making before adding solver work. [`prefixUpTo`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Parallel.lean#L428-L435) builds the next frontier, and [`parRoundTasks`](https://github.com/trbarbour/cleap/blob/8115a2e2128b717f4d5e6edc59109b902f477317/KicsLean/Parallel.lean#L493-L521) then records the prefix again or restarts sequentially on fallback. Even a frontier with no remaining node budget can create one task per entry. Logical visited nodes therefore do not bound task creation or repeated probes. The public `parSearchAt` here uses the pure model. The task equivalence proof gives semantic confidence without measuring compiled performance.

Cap the number of live tasks, group work into chunks, and carry forward computed prefix information before expensive solver calls. Test a wide frontier exactly at budget exhaustion. Preserve the budget-cut signal when skipping zero-share tasks. For C3, inherit committed logical assertions while partitioning available work. Test that a worker never spends a prefix allocation a second time.

## Suggested C3 sequence and acceptance tests

| Slice | Completion test |
| --- | --- |
| C3.0 — meaning and states | Two contradictory guards form a valid state with no model. A repeated key with the same payload is idempotent. An incompatible reuse is detected. Existing binding-only model theorems still compile. |
| C3.1 — leaf reference | Lift the existing successor and alias examples into demanded guards. Compare per-valuation coverage with C1b for an unconditional root guard. Separate siblings with `x = 0` and `x = 1`. An unused guarded failure asserts nothing. |
| C3.2 — pruning | Compare with C3.1 on complete runs. Require preservation of every solution under checked closure. With zero solver credit keep an unresolved live candidate. An inconclusive guard followed by independent failure leaves no unresolved answer. |
| C3.3 — replay and parallelism | Upgrade an unresolved region to a witness and separately to certified closure. Check flags, residual logs and budget conservation across replays and worker permutations. |
| C3.4 — surface and source | Fix the atom grammar and source truth rule. Validate a shared operand, a repeated coefficient, a nonstandard comparison instance, an invalid sort and a private child outside its scope. |

The most informative end-to-end example is a choice of two independently guarded results over the **same** free `x`. Let the left branch require zero and return the first tag. Let the right require one and return the second. Prove that the two tagged assignments are precisely the solutions, reject the two crossed assignments and retain the same relation under replay and parallel scheduling. A test of the two returned tags alone would miss a broken implementation.

## Scope and verification

I reviewed all eight merges following #54 through #61, including the updated #47. GitHub reported a successful workflow run on each reviewed PR head. I checked the designs, implementation paths, theorem premises and regression declarations against the linked revision. Lean and Lake were unavailable locally. The new examples, client eliminator and proof routes above are review arguments and proposed checks. I did not compile them or rerun the project. This document proposes decisions and changes no implementation.
