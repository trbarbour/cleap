# Cleap progress review — PRs #12–#17

14 December 2026 · Codex review of [main at a134f14](https://github.com/trbarbour/cleap/commit/a134f14f969503fb1bbb6c6f04c53c15131a997b) · Follow-up to [the 2c and 3x review](REVIEW-2C-3X.md)

**Recommendation.** Proceed with a small integration of generated code and verified search. First test whether a point-free alias changes sharing. Before generalising narrowing, specify which constructor branches have legal ground instances. The most useful additional proof is that the unifier emits exactly the constraints required by equality.

The previous review identified duplicated choices, a missing merge proof, an unproved scope obligation and an incomplete account of cross-round deduplication. The new work addresses each of them in the tested or proved fragment. The strongest result is coverage of the accumulated, deduplicated answer list for good refining programs when search reports an exhaustive round. The main gap is the connection from source expressions to that result.

## 1. Revisions and evidence

All six PRs merged. Each reviewed PR head had a successful GitHub Actions run. I read the merged sources, tests, theorem statements, reports and task briefs. The GitHub lookup returned no run for the exact final merge SHA. Lean and Lake were unavailable locally, so I did not rerun the build or the proposed regressions. The examples identified as predictions below are static analysis, not observed test failures.

| PR | Change | Head | CI |
|---|---|---|---|
| [#12](https://github.com/trbarbour/cleap/pull/12) | Design revision for sharing, syntax and tier policy | [daf42ec](https://github.com/trbarbour/cleap/commit/daf42ec19bf8fd2d7750d621c6e6fa2b4eccebb0) | [Passed](https://github.com/trbarbour/cleap/actions/runs/49313437099) |
| [#13](https://github.com/trbarbour/cleap/pull/13) | Attribute-based surface in the experimental library | [63a20a1](https://github.com/trbarbour/cleap/commit/63a20a1a9a7604b09c623579351ff9cd9a71d764) | [Passed](https://github.com/trbarbour/cleap/actions/runs/49316510291) |
| [#14](https://github.com/trbarbour/cleap/pull/14) | Briefs for 2d, 3y and T2 | [f8163c6](https://github.com/trbarbour/cleap/commit/f8163c63b405a6d93a4ae5a4d24fc85bf730baa2) | [Passed](https://github.com/trbarbour/cleap/actions/runs/49317372476) |
| [#15](https://github.com/trbarbour/cleap/pull/15) | Rigid lifting combinators, laws and tests | [067a085](https://github.com/trbarbour/cleap/commit/067a0859db489bc02ea337a5ba233cc122b2a767) | [Passed](https://github.com/trbarbour/cleap/actions/runs/49323102985) |
| [#16](https://github.com/trbarbour/cleap/pull/16) | Merge, scope and accumulated search proofs | [2aeeaf5](https://github.com/trbarbour/cleap/commit/2aeeaf518614cf562a2a0cdaa7dffb0ca9794b0c) | [Passed](https://github.com/trbarbour/cleap/actions/runs/49326171522) |
| [#17](https://github.com/trbarbour/cleap/pull/17) | Cleap generator, sharing, names and compatibility | [d54fd0d](https://github.com/trbarbour/cleap/commit/d54fd0d7f2b9db22b2bbbc3191548deb51fa231d) | [Passed](https://github.com/trbarbour/cleap/actions/runs/49336305164) |

## 2. Highest priority — a point-free alias may move a choice

**PR #17 · high confidence from source inspection · proposed regression, unrun**

[Sharing tests Y1.7 and Y1.8](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/Cleap/Tests/Sharing.lean#L49-L54) establish the distinction between constructing a closure once and constructing it twice. In `h` the first application chooses `y` and returns a function that captures it.

```lean
@[logic] def h : N → N → N :=
  fun _ => let y := coin; fun z => add y z
```

[Regression R2](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/Cleap/Tests/Review.lean#L61-L69) also tests a local alias, `let f := h`. A top-level alias goes through an additional transformation. Add this test in the same context as `Sharing.lean`, reusing its `h`.

```lean
@[logic] def aliasH : N → N → N := h

@[logic] def sharedAlias : N × N :=
  let g := aliasH .zero
  (g .zero, g .zero)

#guard answersAre (sharedAlias.L 4 []) [(n 0, n 0), (n 1, n 1)]

@[logic] def separateAlias : N × N :=
  (aliasH .zero .zero, aliasH .zero .zero)

#guard answersAre (separateAlias.L 4 [])
  [(n 0, n 0), (n 0, n 1), (n 1, n 0), (n 1, n 1)]
```

The second test is a control. The first should behave exactly like `let g := h .zero`. I expect the current generator to admit the two mixed pairs in the first case as well.

1. [`isValueExpr`](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/Cleap/Meta/Lift.lean#L158-L179) accepts the bare lifted constant `h` because its first group has positive arity. Reading the constant allocates nothing.
2. [Point-free expansion](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/Cleap/Meta/Lift.lean#L603-L615) calls `etaExpand` and appends all new binders to the definition’s leading group. [Lean 4.25.0’s implementation](https://github.com/leanprover/lean4/blob/v4.25.0/src/Lean/Meta/Basic.lean#L2470-L2471) telescopes the inferred function type. It has no knowledge of Cleap’s group boundary after the first argument of `h`.
3. The resulting shape is equivalent to `fun x z => h x z`. The [recorded group arity](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/Cleap/Meta/Lift.lean#L675-L688) can therefore become two. [Partial application](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/Cleap/Meta/Lift.lean#L287-L314) now defers calling `h` until the second argument arrives. Each invocation of `g` can construct a new choice.

The existing value check asks whether evaluating the expression allocates IDs. It also needs to account for what happens **between successive applications**. Inspect the generated `aliasH.L` and its recorded group arity. Compare choice IDs in both calls, as well as the answer multiset.

**Suggested fix.** For a known callee, bound expansion by the remaining parameters in its first recorded group. Preserve the returned function as a value beyond that point. For a function parameter with unknown grouping, avoid flattening through its arrows. Test a forwarding function `def forward (f : N → N → N) := f` applied to `h`, and retain the point-free `List.zip` regression. If a different source grouping is intentional, specify why introducing an alias should change a program’s answers.

## 3. Narrowing needs evidence about fields, including ignored ones

**PRs #12 and #17 · design issue for integration and Q15**

The [design](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/doc/DESIGN.md#L70) relies on a default ground term for each unresolved variable. A `Nonempty` witness at the outer type cannot justify every constructor branch. [Generated narrowing](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/Cleap/Meta/Types.lean#L300-L322) currently offers every constructor and creates a hole for every field.

### 3.1 Empty element types

Consider this proposed test after providing a lift for an empty element type.

```lean
@[logic] def hasElement (xs : List Empty) : Bool :=
  match xs with
  | [] => false
  | _ :: _ => true

@[logic] def query : Bool := hasElement free
```

`List Empty` is inhabited by `[]`. Its only possible ground shape is nil. If narrowing admits a cons and the matcher ignores its head, the branch can return true without ever trying to instantiate an element of `Empty`. A default for the whole list cannot repair this. Under a finite ground interpretation, only false is valid. If the generator rejects the type earlier, pin that rejection and document the restriction.

Require a witness of ground inhabitation for each offered constructor’s fields, prune impossible constructors, or conservatively reject narrowing unsupported types. A proof can justify skipping impossible branches. Merely lacking an instance is insufficient evidence of impossibility. Preserve original constructor indices and arities when filtering branches.

### 3.2 Function-valued elements

[The direct `free` check](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/Cleap/Meta/Lift.lean#L327-L334) rejects function types. A container can bypass that outermost check. [`instNonDetFun`](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/Cleap/Prelude.lean#L40-L53) implements `hole i` as a function returning the same result hole for every argument. A free `List (Bool → Bool)` can therefore expose a function-valued child during cons narrowing. The ban on function fields declared directly in an inductive type does not address a polymorphic list instantiated at an arrow.

For a regression, match the list, fail on nil, and on `f :: _` return `(f false, f true)`. A constant-hole interpretation excludes the identity and negation cases. D27 excludes free functions, so the intended outcome should be a clear rejection of unsupported narrowing. Preserve ordinary deterministic lists of functions and choices between known functions where supported.

Both examples favour a capability for generating valid fresh values separate from the ability to carry choices, guards and failure. Verify admissibility through instantiated fields and recursive types. A type such as `Box Nat` needs a structured witness. A type with only a recursive constructor has no finite ground witness.

## 4. What step 2d proves, and what equality still needs

**PR #16 · major progress · distinguish the map theorem from the source operation**

[REPORT-2d.md](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/REPORT-2d.md) records the proof work. I checked the relevant statements against [TASK-2d.md](TASK-2d.md).

| Previous issue | Result in the merged code |
|---|---|
| Assumed `MergeSpec` | [`mergeSpec`](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/KicsLean/Unification.lean#L757-L852) is now a theorem. The depth argument counts constructor keys, which recursive alias merges preserve. |
| Scope of emitted bindings | [Peano and Boolean `unify_good`](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/KicsLean/Goodness.lean#L386-L495) establish goodness from good inputs. The continuation lemmas handle the larger scope under narrowing. |
| Scope errors hidden by inconsistent equations | [Three-way tests](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/KicsLean/Tests.lean#L842-L957) distinguish success, inconsistency and scope failure, including failure positions and non-vacuity checks. |
| Unsafe deduplication for arbitrary programs | [`Refining.search`](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/KicsLean/Search.lean#L558-L575) is the documented iterative interface. `searchAllRounds` retains the old behaviour for comparison and remains callable. [R2](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/KicsLean/Tests.lean#L163-L179) records the counterexample. |
| Coverage after deduplication | [`Refining.search_complete`](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/KicsLean/Accumulated.lean#L425-L442) proves E2. [Concrete applications](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/KicsLean/GoodPrograms.lean#L211-L228) cover guarded doubling and addition. |

### 4.1 The exact guarantee of E2

Given refinement, goodness at every fuel, the requisite type laws and an exhaustive result, E2 produces a scheduled fuel `n` such that every semantic value at every `m ≥ n` under a coherent valuation is represented in the accumulated answer list under that same valuation. The proof uses stability, per-round coverage and preservation of earlier answers through suppression. Equal maps have the same satisfying valuations. The final argument does not need to compare the two operational values directly.

Two qualifications matter for users of the theorem.

- The public statement gives an existential threshold. It does not expose a named last-executed-round field. It is a conditional coverage theorem. It does not guarantee that a particular budget, or any budget, reaches an exhaustive round.
- The general theorem still requires `Good` and the appropriate instances. The former unproved merge assumption has gone, and the named prototype programs have proofs of goodness. The generator does not yet supply these proofs for arbitrary definitions. Lists, pairs and colours do not have the same completeness proof coverage as Peano numbers and Booleans.

A useful follow-up corollary would state equality between the union of all semantic answers over fuel and the instances of the accumulated exhaustive result. Make explicit how semantic values at earlier fuel persist to the E2 threshold, and combine this with soundness. Keep eventual discovery under growing node budgets as a distinct fairness question.

### 4.2 Does `=:=` express equality?

The [design’s unification specification](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/doc/DESIGN.md#L197) refers to the operands `a` and `b`. [`addBinds_spec`](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/KicsLean/Unification.lean#L883-L939) instead takes an already emitted binding list. It characterises the solutions of that list. [`unify_good`](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/KicsLean/Goodness.lean#L411-L413) says that the result of building a unification computation is good. Neither statement by itself connects the meaning of the generated bindings to equality of the operands.

For example, a hypothetical unifier that always returned `.true` would preserve goodness and emit no malformed lists. It would fail the existing regression tests, but these two proof statements would not expose the error. I found no general operand-equality theorem closing this gap in the reviewed runtime. This is a specification and proof gap, not evidence that the implemented unifier returns the wrong result on supported inputs.

A first target for Peano and Boolean values is the following property under each coherent valuation where both operands evaluate to values.

```text
sem σ a = value x
sem σ b = value y
────────────────────────────────────────────────────────
sem σ (unify s a b) = value true  ↔  x = y
```

Extend it with a separate treatment of failure, guards, cuts and partial inputs. Generalise the induction to `bindK` and `unifyK` with an accumulated list and continuation. State how successful continuation invocation corresponds to agreement of the operands and satisfaction of the accumulated constraints.

**A concrete warning about the quantifiers.** Take `x = .hole i : N.L` and a valuation mapping every ID to `.app 1 []`. It is coherent because every arity is zero. [Peano decoding](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/KicsLean/Meaning.lean#L175-L191) rejects this malformed successor. Yet [self-unification](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/KicsLean/Lifted.lean#L171-L196) sees identical IDs, emits no binding, and succeeds. Thus a claim that success under *every coherent valuation* implies both Peano operands decode would be false. Use the successful evaluation premises above, a well-sorted valuation, or an explicitly untyped equality interpretation. Keep the narrower theorem separate from the stronger claim that every answer has a well-typed source instance.

### 4.3 Test independence

The strengthened binding tests are a substantial improvement. The [R1 oracle](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/KicsLean/Tests.lean#L1075-L1110) augments a finite family of numeral valuations with witnesses derived from the maps. This recovers successes whose witnesses lie beyond the small numeral bound. For rejected inputs a finite family can still miss a witness. Keep the independently implemented reference unifier and extend comparisons to generated operand pairs and order permutations. The formal map theorems carry more weight here than raw counts of sampled valuations.

## 5. PR #15 — rigid lifting

The [T2 implementation](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/KicsLean/Rigid.lean#L200-L225) passes fully known arguments to ordinary functions. It includes one-, two- and three-argument combinators and adapters with decidable preconditions. An unmet precondition yields failure. The [brief](TASK-T2.md) requires the main laws for unary and binary lifts on Peano and Boolean types. Avoid extending that proof claim to every executable instance or to `rigid3` without corresponding evidence.

### 5.1 The right semantic comparison

[The completeness results](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/KicsLean/RigidProofs.lean#L1098-L1116) use fuel sufficient for the ground inputs along the branches selected by the valuation. Counting the deepest hole on an unselected branch would obscure this useful bound. The proofs preserve the same argument-monotonicity form used by tier 1.

[`rigid1_subset`](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/KicsLean/RigidProofs.lean#L1142-L1149) takes a premise that the tier 1 lift eventually returns the original result on a semantically known input. It concludes that a rigid result can also be obtained at some tier 1 fuel. This avoids promising that tier 1 always finds the value in the same round. It also clarifies the next proof obligation for D22. A decision-map theorem and a valuation-based premise need a connecting lemma or a common formulation.

### 5.2 What an ordinary user will notice

The [T2 measurements](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/REPORT-T2.md#L76-L90) show why a function’s tier belongs in its documented semantics. For `x + y =:= 2` with two fresh Peano variables, both lifts can find three solutions, but their ability to establish exhaustiveness differs.

| Narrowing fuel | Rigid nodes | Rigid answers | Tier 1 nodes | Tier 1 answers | Tier 1 exhaustive |
|---:|---:|---:|---:|---:|---|
| 1 | 9 | 0 | 6 | 1 | No |
| 2 | 19 | 1 | 9 | 2 | No |
| 3 | 33 | 3 | 10 | 3 | Yes |
| 4 | 51 | 3 | 10 | 3 | Yes |
| 5 | 73 | 3 | 10 | 3 | Yes |

The rigid version remains cut at every measured fuel. It enumerates the input grid before applying ordinary addition. The tier 1 version can rule out larger inputs from the structure of the equation. [K7](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/KicsLean/RigidTests.lean#L113-L123) also shows a rigid constant function producing repeated copies of 1 for distinct ground inputs, while the tier 1 version produces one exhaustive answer. That multiplicity is consistent with reporting derivations.

State the infinite-domain limitation precisely. A demanded, unconstrained infinite argument that reaches enumeration and leaves an unpruned infinite path prevents finite exhaustion. A failing earlier argument, a discarded call or an existing binding can change that conclusion. Keep the tier visible in diagnostics.

### 5.3 Runtime and generator are separate

[`logic_rigid`](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/Cleap/Meta/Surface.lean#L34-L43) records the policy. It does not yet generate a call to the T2 combinators. An undeclared existing function is assigned tier 2 by policy, but calling it from a logic body still produces a diagnostic. This was an intentional division of work. Test the first automatically generated rigid adapter with both a known argument and a shared choice before advertising transparent reuse of ordinary library functions.

## 6. PRs #12–#14 and #17 — surface, sharing and generator

### 6.1 What changed since the last review

- [PR #12](https://github.com/trbarbour/cleap/pull/12) makes the tier policy explicit and records the sharing rules. [PR #13](https://github.com/trbarbour/cleap/pull/13) removes the reserved keyword in the experimental library. [PR #14](https://github.com/trbarbour/cleap/pull/14) divides the work into independently testable runtime, proof and generator tasks.
- [PR #17](https://github.com/trbarbour/cleap/pull/17) implements the new surface in `Cleap`. The [compatibility check](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/scripts/check-compat.sh) compares modules with identical bodies, one importing Cleap. The paired builds pin representative ordinary Lean declarations, including identifiers named `logic`. This is meaningful regression coverage for L1, although it cannot establish universal compatibility.
- The two central sharing concerns from the prior review were confirmed on the old lifter and addressed. [`liftRedex`](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/Cleap/Meta/Lift.lean#L237-L254) binds arguments once. [`partialApp`](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/Cleap/Meta/Lift.lean#L287-L314) binds supplied expressions outside the generated closure. The [sharing suite](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/Cleap/Tests/Sharing.lean#L26-L81) exercises lambda applications, captures, curried closures, choices between functions and mapping a partial application versus a fresh choice.
- Additional fixes preserve shared expression discriminants and suspend sibling calls once **per source occurrence**. This matters when two syntactically identical calls create independent choices. The mixed structural-recursion example now passes, including a scrutinee variant. Keep the [combination regressions](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/Cleap/Tests/Review.lean) alongside the original table.
- The [generator audit](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/Cleap/Tests/Audit.lean) pins 285 recorded declarations as structural and axiom-free. The generator shares the runtime ID and supply representation. [The test enumerator](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/Cleap/Tests/Basic.lean#L112-L127) is deliberately limited. It treats holes, guards, cuts and budget exhaustion as unresolved. The sharing results therefore test generated choice behaviour independently of the verified search engine.

### 6.2 Names and attributes

[Temporary stubs](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/Cleap/Meta/Names.lean#L37-L62) let Lean perform name resolution at the intended public names. A `finally` restores the environment. [The surface implementation](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/Cleap/Meta/Surface.lean#L213-L282) renames references and reinstalls matchers and skeletons. This addresses the namespace and alias clashes in the earlier prototype. Continue testing failed elaborations, especially failures after multiple members and auxiliary declarations have been processed.

The [reported stub measurements](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/REPORT-3y.md#L108-L116) show 171 ms for one additional definition with 1,000 visible definitions, versus 14.2 ms with mentioned-name filtering. The full module took 88.7 seconds with all stubs. Recreating every preceding stub on every declaration leads to quadratic total work. Keep filtering opt-in until name resolution through notation and macros agrees with the complete mode. Test a macro that expands to a logic declaration whose name is absent from the input syntax, including a conflicting plain name.

[Attribute forwarding](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/Cleap/Meta/Surface.lean#L321-L328) applies the retained attributes to the lifted declaration. Follow the report’s recommendation to allow only attributes with tested semantics on the new type. In particular, reject attributes that replace executable behaviour or assert a contract with the original type. Test that rejection leaves no skeleton, lifted declaration or stale tier entry. Do not rely on an audit of a fixed test corpus to enforce the policy on downstream definitions.

## 7. What to integrate next

Start with a narrow end-to-end demonstration. The input should be an ordinary `@[logic]` definition, the output a generated `Refining` program usable by `Refining.search`, and the final theorem should connect the returned instances to the intended source relation.

| Priority | Deliverable | Acceptance evidence |
|---|---|---|
| 1 | Preserve application boundaries | Direct, local-alias, top-level-alias and forwarding versions of `h` agree. Shared and separate calls still differ. |
| 2 | Connect one generated Peano type to the runtime | Generate or reuse normalisation, interpretation, refinement, goodness and the search laws. Run the original sharing tests through actual search. |
| 3 | Connect unification to equality | Prove the operand theorem in section 4.2 for Peano and Boolean values. Include self-unification, incompatible constructors, aliases, cycles and shared choices. |
| 4 | Demonstrate a source-level solution set | For `x + y =:= 2` return `x` and prove the exhaustive instances are exactly 0, 1 and 2. Retain a smaller cut round as a negative control. Returning the pair can follow once product laws are available. |
| 5 | Connect tier 2 | Automatically lift a rigid call, preserve sharing, and test a false precondition. Contrast its flags with a narrowing definition. |
| 6 | Generalise admissible fresh values | Cover a pair, a boxed value, a list with an empty element type and a list of functions. Test ground witnesses and unsupported-domain diagnostics. |

Prefer shared proof combinators for weakening, constructor scope extension and continuations over duplicating proofs per result type. Preserve the hand-written implementation as an independent reference during integration.

## 8. Documentation updates

The next design revision should record the following distinctions.

- **D10 and D22.** The merge theorem and scope obligations for the supported fragment are proved. Distinguish preservation of solutions for a binding list from the operand-level semantics of the unifier producing it.
- **D12 and D23.** State E2 for the deduplicated result and list its hypotheses. The implementation stops on [`flags.exhaustive`](https://github.com/trbarbour/cleap/blob/a134f14f969503fb1bbb6c6f04c53c15131a997b/KicsLean/Search.lean#L547-L575). D23 permits stopping earlier at a fixed node budget without narrowing cuts or undecided branches. If implemented, retain the budget-cut flag.
- **D20.** Record the conditional, eventual tier comparison, the enumeration cost of unconstrained infinite inputs and the remaining generator connection.
- **D27 and Q13.** Specify the allocation point for each arrow of a function value, the leading group of a definition, expression discriminants, sibling occurrences and point-free forwarding. Record the measured cost of temporary stubs.
- **Q15.** Distinguish inhabitation of a type from inhabitation of each constructor’s fields. Define which domains may be generated through polymorphic containers.

The project is ready to integrate its strongest results on a small example. A single proof from a generated query to the intended set of ground answers would now establish more than another large batch of independent examples.
