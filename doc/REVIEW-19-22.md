# Cleap review of PRs #19–#22

15 December 2026 · Codex review · [Revision f38dc55](https://github.com/trbarbour/cleap/commit/f38dc55cc772fb91f5b7b118f88e141332f8a1f1) · [Previous review](REVIEW-3Y-2D-T2.md)

**Recommendation.** Keep all four changes and proceed to step 3i. PR #19 fixes the predicted sharing error. PR #20 proves the missing relationship between unification and operand equality for Peano numbers and Booleans. PR #22 rejects both bad container examples from the previous review. Its admission check needs an explicit restriction on indexed families before its result is used outside the current generator.

The next useful milestone is a small generated query with a proof of its exact answer set. Keep the hand-written runtime as a reference. There is no need to wait for general indexed-family support or arithmetic solvers.

## 1. Review scope

| PR | Revision | CI | Assessment |
|---|---|---|---|
| [#19](https://github.com/trbarbour/cleap/pull/19) | [edefd8a7](https://github.com/trbarbour/cleap/commit/edefd8a72bba69ab0f94d7b0b646088e4de2eb20) | [Passed](https://github.com/trbarbour/cleap/actions/runs/49438993899) | Preserves the first application boundary in point-free aliases |
| [#20](https://github.com/trbarbour/cleap/pull/20) | [51243064](https://github.com/trbarbour/cleap/commit/51243064c800cb37fe8a9edd70d864f2674b2b87) | [Passed](https://github.com/trbarbour/cleap/actions/runs/49440086211) | Closes the operand-equality proof gap in the stated fragment |
| [#21](https://github.com/trbarbour/cleap/pull/21) | [bec9daa1](https://github.com/trbarbour/cleap/commit/bec9daa19471e809e5103e9333a0a4d1294f9021) | [Passed](https://github.com/trbarbour/cleap/actions/runs/49440299501) | Relocates seven reports without changing their contents |
| [#22](https://github.com/trbarbour/cleap/pull/22) | [b6e5a2b7](https://github.com/trbarbour/cleap/commit/b6e5a2b73194bf568ab5e2b143dbc178f61d8925) | [Passed](https://github.com/trbarbour/cleap/actions/runs/49441141536) | Rejects unsupported fresh values through container fields |

All four PRs merged. In merge order they were #19, #20, #22 and #21. I checked the merged sources, theorem statements, tests and report contents. GitHub returned successful runs for all four PR heads and no separate run for the exact final merge SHA. Lean and Lake were unavailable locally. I did not rerun the build. The pre-fix reproductions below are attributed to the PR authors. Proposed additional tests are marked as such.

## 2. Findings by priority

| Priority | Finding | Recommended disposition |
|---|---|---|
| Before extending the checker | The admissibility algorithm ignores constructor result indices. A standalone check can accept an empty fibre. | Reject indexed families in the checker itself for now. The existing deriving restriction limits exposure. |
| Before claiming general answer inhabitation | A Boolean fixed-point result supplies no typed witness for an open answer. | Retain a finite witness recipe or construct a sort-directed model separately. |
| Before relying on the design as a status document | D10 records the merge proof, while the meaning, specification and roadmap still call it open. | Reconcile the claims with the actual hypotheses in the sources. |
| Regression coverage | The equality oracle allows either failure or cut for some operands. The Boolean test count in the PR description is also low by a factor of two. | Add exact demand tests and pin the Boolean family size. |

I found no reason to revert the reviewed changes. The first finding concerns the scope of a checker. I did not establish a wrong answer from a supported source program at this revision.

## 3. PR #19 — Point-free aliases

The [previous review](REVIEW-3Y-2D-T2.md) predicted that full eta expansion could move the allocation of a choice across a function-return boundary. [PR #19](https://github.com/trbarbour/cleap/pull/19) reports reproducing the defect in both the top-level alias and forwarding examples. The old generator recorded group arities 2 and 3 respectively. Both shared queries admitted mixed pairs.

For the definition

```lean
@[logic] def h : N → N → N :=
  fun _ => let y := coin; fun z => add y z
```

the first application allocates `y`. Applying the resulting closure twice must reuse that choice. An alias that turns both arguments into one leading group defers this allocation until the second application.

[`etaBound`](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/Cleap/Meta/Lift.lean#L182-L199) now uses the head’s recorded group arity, or the parameter and field counts of a constructor. It subtracts arguments already supplied and returns no bound when the group is complete or the head is unknown. [The caller](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/Cleap/Meta/Lift.lean#L625-L640) uses a bounded telescope and retains the value-expression check. These checks address different risks. Moving an argument expression inside a lambda can duplicate work that allocates choices. Expanding past a group boundary can duplicate a choice even when the original expression was just a constant.

The [B1–B5 regressions](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/Cleap/Tests/Boundaries.lean) check both behaviour and arity metadata. In particular, the separate-call controls guard against an overcorrection that would share every call.

| Form | Recorded arity | Expected behaviour |
|---|---:|---|
| `h` | 1 | Applying once and reusing the closure gives two equal pairs |
| `aliasH := h` | 1 | Same shared result, four pairs for two separate calls |
| `aliasH2 := aliasH` | 1 | Sharing survives a second alias |
| `forward f := f` | 1 | The unknown function retains its grouping |
| `aliasH0 := h .zero` | 0 | A let-bound use shares the already selected closure |

**Additional proposed regression.** Exercise the subtraction in `etaBound` with a partially supplied first group. Inside the existing boundary tests, define a function with two leading arguments followed by a choice and a returned function.

```lean
@[logic] def h2 : N → N → N → N :=
  fun _ _ => let y := coin; fun z => add y z

@[logic] def oneLeft : N → N → N := h2 .zero

@[logic] def sharedOneLeft : N × N :=
  let g := oneLeft .zero
  (g .zero, g .zero)
```

Expect `oneLeft` to record arity 1 and the result to contain only (0,0) and (1,1). Two separate applications of `oneLeft .zero` should permit all four pairs. Repeat with a leading implicit type parameter to check that the arity and application counts use the same convention.

The current tests compare choice results with [a bounded test enumerator](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/Cleap/Tests/Basic.lean#L112-L127). That is appropriate for these closed examples. Repeat a representative subset through the runtime search API during integration.

## 4. PR #20 — Equality of the operands

### 4.1 The new result

This closes the central mathematical gap identified in the previous review. Three separate properties now have distinct statements.

| Question | Evidence |
|---|---|
| Does the unifier preserve the scope invariant? | [`N.L.unify_good` and `Bool.L.unify_good`](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/KicsLean/Goodness.lean#L411-L495) |
| Does adding a binding list preserve exactly the appropriate valuations? | [`mergeSpec` and `addBinds_spec`](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/KicsLean/Unification.lean#L851-L939) |
| Does successful unification mean that the operands agree? | [Peano results](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/KicsLean/Equality.lean#L482-L537) and [Boolean results](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/KicsLean/Equality.lean#L685-L721) |

The third statement rules out the hypothetical always-successful unifier that motivated the review. The proof uses [`gsem`](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/KicsLean/Equality.lean#L209-L226), which gives a hole its ground term before decoding. [`UnifyOutcome`](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/KicsLean/Equality.lean#L121-L132) carries the accumulated bindings and continuation. For value operands it permits immediate failure on unequal terms, or continuation with new obligations satisfied exactly when the two terms agree. [`unify_done_sem` and `outcome_top`](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/KicsLean/Equality.lean#L410-L434) connect that result to the actual guard, including reversal of the binding list.

For Peano operands, coherence relates a constructor’s argument to its child ID. The Boolean proof needs no coherence premise because its constructors have no children. The typed theorem uses successful decoding of both operands. Injectivity on successfully decoded terms makes the ground-term comparison agree with equality of Lean values.

### 4.2 Exactly what follows

- `unify_true_iff` characterises success by a common ground term. `unify_ne_false` rules out a returned Boolean false. A mismatch fails.
- `unify_sem` gives the typed equality result when both operands evaluate to values. The premises matter. [`selfUnify_illTyped`](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/KicsLean/Equality.lean#L531-L537) formalises the earlier counterexample. The constant valuation `.app 1 []` is coherent but cannot decode as a Peano successor. A hole still unifies with itself.
- [`unify_cycle`](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/KicsLean/Equality.lean#L749-L775) rules out `x =:= succ x` semantically. The alias, successor-hole and shared-choice corollaries exercise distinct parts of the interpretation.
- `unify_cut` gives a one-way implication. The result can be cut only when an operand is cut. A mismatch can be detected before inspecting a cut field.

This establishes equality for the two hand-written lifted types. A generated unifier for a type with several fields will need a corresponding continuation argument for successive fields. A useful next case is a pair whose first field disagrees and whose second field is cut.

### 4.3 Test audit

[EqualityTests.lean](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/KicsLean/EqualityTests.lean) computes expected results from operand meanings independently of the unifier. It includes ill-typed terms, choices, aliases, guards, failure and cuts. The Peano family has 17 operands and 32 valuations, giving 9,248 ordered comparisons. The Boolean family has eight operands and `3 × 3 × 2 = 18` valuations, giving **1,152** ordered comparisons. The PR description reports 576. This is a reporting discrepancy. Pin `#guard bresults.length = 18 * 8 * 8` beside the existing outcome checks.

The [expected-result predicate](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/KicsLean/EqualityTests.lean#L43-L56) deliberately accepts failure or cut when a cut is present. That matches the theorem. It cannot detect every change in demand. Add exact regressions for the current [left-to-right behaviour](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/KicsLean/Lifted.lean#L202-L234) if the project wants to preserve these observations.

| Left | Right | Current result | Reason |
|---|---|---|---|
| `zero` | `succ cut` | Failure | Constructor clash is visible immediately |
| `succ zero` | `succ cut` | Cut | Comparing the children needs the right child |
| `fail` | `cut` | Failure | The left operand ends evaluation |
| `cut` | `fail` | Cut | The left operand already exhausted fuel |

This distinction affects whether a search can declare exhaustive failure at the current fuel. Equality on values does not imply symmetry of cut behaviour.

## 5. PR #22 — Which types can be fresh?

### 5.1 The supported fragment

The author of [PR #22](https://github.com/trbarbour/cleap/pull/22) reports that `hasElement free` at `List Empty` previously returned both Booleans and `List (Bool → Bool)` escaped the direct function-type rejection. [The new tests](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/Cleap/Tests/Admissible.lean) reject both fresh domains, retain deterministic uses and still allow choices between known functions. Those are the right distinctions.

[`reachTypes` and `inhabitedTypes`](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/Cleap/Meta/Admissible.lean#L68-L114) build a finite graph of reachable field types and compute a least fixed point. A type becomes inhabited when some constructor has all its fields marked inhabited. A cycle with no base case cannot mark itself. Requiring every reachable field type to be inhabited then justifies offering every constructor in the ordinary non-indexed fragment with independent fields.

The revised queue counts distinct encountered expressions rather than repeated field occurrences. The 70-field `Wide` test is useful. The code uses weak-head normalisation and expression equality, so definitionally equal types with different inner argument syntax can still occupy separate entries. Describe the 64-entry limit as a conservative implementation bound. Add exact boundary cases with 64 and 65 distinct reachable types.

### 5.2 A limit of the checker — indexed results

[`admissibleFields`](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/Cleap/Meta/Admissible.lean#L49-L60) instantiates constructor parameters and examines the remaining binder types. It discards the constructor’s result. [`reachTypes`](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/Cleap/Meta/Admissible.lean#L76-L88) takes `iv.numParams` arguments and visits every constructor without checking `iv.numIndices`.

**Proposed standalone regression, inferred from the code and unrun.** Use the test command already defined in `Cleap/Tests/Admissible.lean`.

```lean
inductive OnlyTrue : Bool → Type where
  | yes : OnlyTrue true

#check_admissible (OnlyTrue false)
#check_admissible (List (OnlyTrue false))
```

The constructor `yes` has no fields. The current fixed point can mark `OnlyTrue false` inhabited even though the constructor returns `OnlyTrue true`. The list case shows why checking only the outermost type would be insufficient.

[`Types.lean`](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/Cleap/Meta/Types.lean#L103-L110) already rejects indexed families when deriving lifted types. That independently restricts the normal source route. I would treat this as a missing precondition of the standalone checker, with a concrete hazard for D26. Add an explicit rejection when `iv.numIndices ≠ 0` at each visited node. If indexed support is introduced later, require the selected constructor’s result indices to be compatible with the requested indices and justify any constraints on its fields.

### 5.3 Ground witnesses

The fixed point records a Boolean. The existing runtime model still needs to choose well-typed ground values for open answers at types without nullary constructors. These are separate tasks. In particular, a type may have a ground inhabitant with a nonzero constructor index or a structured value as its only default.

A practical extension is to record the first successful constructor and the witness references for its fields when a type is marked. Each field witness must already exist, so dependencies point back to earlier discoveries. This gives a finite recipe even for mutually recursive types. Connect each unresolved ID to the correct recipe through its sort context and prove that the constructed term decodes. Keep rejection conservative until that connection is available.

Test a single-constructor box, a recursive type with its base constructor second, and mutually recursive types with a base in only one member. Exercise both an entirely open answer and a partially decided one with shared children. Do not use the existence of a root `Nonempty` instance as the sole justification.

## 6. PR #21 — Report relocation and status consistency

I compared the retrieved text of all seven moved reports against their original paths at PR #21’s base. All seven matched. For the two Lean files changed by the move, removing the added `doc/reports/` prefix reproduced the previous text exactly. The [step 2b review](REVIEW-2B.md) now uses relative links into [reports](reports/). Older pinned links correctly retain their historical paths.

The remaining issue is status drift in [DESIGN.md](DESIGN.md), separate from the mechanical relocation.

| Passage at the reviewed revision | Correction |
|---|---|
| [Meaning, lines 70–72](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/doc/DESIGN.md#L70-L72) | State the supported type and goodness hypotheses. The merge case, scope proofs and accumulated coverage now exist for the prototype. General structured defaults are still pending. |
| [Map specification, lines 197–199](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/doc/DESIGN.md#L197-L199) | Replace the statement that merging two decided variables is only specified. Keep the distinction between binding-list correctness and operand equality introduced by #20. |
| [D10](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/doc/DESIGN.md#L431) | This row already records the merge proof. Use it as the consistency check against the older passages. |
| [Roadmap, lines 485–493](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/doc/DESIGN.md#L485-L493) | Record 2d, 3y and T2 as completed in their respective scopes. Identify the remaining integration work rather than scheduling the three completed tasks again. |

The relevant references are [step 2d](reports/REPORT-2d.md), [step 3y](reports/REPORT-3y.md), [T2](reports/REPORT-T2.md) and [the follow-up trace](TRACE.md#L224-L230). The closure of the earlier proof obligations does not automatically provide instances and generated proofs for new data types.

## 7. Next milestone — one end-to-end query

The first integration target should make the result easy to falsify. For fresh Peano variables `x` and `y`, constrain `x + y =:= 2` and return `x`. The intended ground answer set is exactly `{0, 1, 2}`. Returning just `x` avoids introducing a separate product proof obligation.

1. Generate the lifted operations and connect them to the actual runtime, including normalisation, semantics and unification. Keep the hand-written definitions as references.
2. Establish source correspondence for addition on the relevant inputs and use the operand-equality theorem with its decoding premises. Show how the source variables receive distinct IDs and repeated occurrences of each variable share one ID.
3. Generate the refinement and goodness evidence required by [`Refining.search_complete`](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/KicsLean/Accumulated.lean#L425-L442). The [hand-written guarded addition result](https://github.com/trbarbour/cleap/blob/f38dc55cc772fb91f5b7b118f88e141332f8a1f1/KicsLean/GoodPrograms.lean#L221-L228) is a useful template.
4. Prove both inclusions. Each reported instance must satisfy the source equation. Each of 0, 1 and 2 must be represented by a reported answer under a suitable valuation. Demonstrate one concrete exhaustive budget so the conditional result is non-vacuous.
5. Retain lower-fuel and node-budget controls. Show that an incomplete round cannot justify a negative conclusion. Run the alias and forwarding examples through the same runtime.

After that, connect a rigid adapter and extend the witness construction. This sequence tests whether the separate generator, mathematical semantics and operational proofs compose into a user-visible guarantee.
