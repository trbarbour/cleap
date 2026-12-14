# Cleap progress review — steps 3x and 2c

14 December 2026 · Codex review · Follow-up to the [step 2b review](REVIEW-2B.md)

**Recommendation.** Merge PR #9 as experimental work and PR #10 as an intermediate proof milestone. Before adopting the generator for production, test whether beta reduction and partial application preserve call-time choice. Before claiming end-to-end completeness, discharge the remaining unification and program hypotheses and prove that the public search interface preserves coverage.

| Change | Revision reviewed | Evidence |
|---|---|---|
| [PR #9 — automatic transformation](https://github.com/trbarbour/cleap/pull/9) | [2224eab](https://github.com/trbarbour/cleap/blob/2224eab2ff54a644020883a033a36dfb8844b731/REPORT-3x.md) | [CI passed](https://github.com/trbarbour/cleap/actions/runs/49215177708) |
| [PR #10 — valuation semantics and proofs](https://github.com/trbarbour/cleap/pull/10) | [495ea99](https://github.com/trbarbour/cleap/blob/495ea994c3e865f6957f44ee8a8ca4af9f0e9939/REPORT-2c.md) | [CI passed](https://github.com/trbarbour/cleap/actions/runs/49215350357) |

Both PRs were open and individually mergeable at review time, based on [e1d8fe2](https://github.com/trbarbour/cleap/commit/e1d8fe26e884c2fabc1fa2b9928083a3fa5add80). I reviewed the sources, tests, reports and CI results against the [3x brief](TASK-3x.md) and [2c brief](TASK-2c.md). I did not run a local Lean build. The proposed counterexamples below are schematic regression tests. Their predicted failure modes require confirmation against generated code.

## 1. PR #9 — Automatic transformation

### 1.1 Recovering existing definitions

The largest engineering uncertainty in the previous review was how to recover the structural recursion of imported Lean functions. The experiment found a promising source in [`Lean.Elab.Structural.eqnInfoExt`](https://github.com/trbarbour/cleap/blob/2224eab2ff54a644020883a033a36dfb8844b731/Experiments/Meta/LiftFun.lean#L720-L735). It exposes the pre-definition before `brecOn` compilation, including the recursive argument position. This worked for the imported core examples.

The experiment generated lifted inductive types, including nested and mutual types, recovered case trees and transformed recursive functions including `map` and `foldl`. The tests distinguish shared and independent choices in the examples below. The [audit](https://github.com/trbarbour/cleap/blob/2224eab2ff54a644020883a033a36dfb8844b731/Experiments/Audit.lean) checks 150 recorded generated declarations for structural recursion and absence of axioms.

Adopt structural pre-definitions as the primary tier 1 source. Isolate the Lean-internal lookup behind a small interface and retain imported-definition tests across toolchain upgrades.

### 1.2 High priority — beta reduction can duplicate a shared computation

[`liftExpr`](https://github.com/trbarbour/cleap/blob/2224eab2ff54a644020883a033a36dfb8844b731/Experiments/Meta/LiftFun.lean#L443-L456) begins with `let e := e.headBeta`. Head beta reduction also occurs during body and case-tree recovery. Consider

```lean
logic def example : N :=
  (fun x => add x x) coin
```

Call-time choice requires the answer set `{0, 2}`. If beta reduction substitutes the unevaluated argument twice before lifting, the lifter sees `add coin coin`. It can then allocate two fresh supply sites and admit 1. A structural, axiom-free declaration can still have that wrong answer set.

The [existing tests](https://github.com/trbarbour/cleap/blob/2224eab2ff54a644020883a033a36dfb8844b731/Experiments/X4/Skeletons.lean#L168-L177) check `double` and `twoCoins`. Include direct lambda application and shared lets in the same regression suite.

| Expression | Required results |
|---|---|
| `double coin` | 0, 2 |
| `add coin coin` | 0, 1, 2 as a set |
| `(fun x => add x x) coin` | 0, 2 |
| `let x := coin; add x x` | 0, 2 |
| `(fun x => (x,x)) coin` | (0,0), (1,1) |
| `(fun _ => 1) failed` | 1 |

Inspect both generated IDs and final answers. A suitable translation of a source beta redex binds the lifted argument once, as in `let x := argument; body`. Keep reductions that eliminate administrative lambdas introduced during matcher elaboration where they preserve sharing. Check the earliest representation available to the lifter, since a redex lost before that point requires an earlier intervention.

### 1.3 Partial application and captured choices

The [under-applied constant case](https://github.com/trbarbour/cleap/blob/2224eab2ff54a644020883a033a36dfb8844b731/Experiments/Meta/LiftFun.lean#L503-L507) eta-expands the expression. Consider

```lean
let f := add coin
(f zero, f zero)
```

Under the intended call-time semantics the supplied argument belongs to the construction of `f`. The two calls should give only equal pairs. Expanding `f` directly to `fun x => add coin x` can move allocation of the choice into each invocation, admitting all four pairs.

The intended capture is explicit in this form.

```lean
let captured := coin
let f := fun x => add captured x
(f zero, f zero)
```

Test the two constructions against each other, with a fresh choice inside the lambda as a control. This exercises a different transformation from beta reduction.

### 1.4 Curried applications

[`liftLambda`](https://github.com/trbarbour/cleap/blob/2224eab2ff54a644020883a033a36dfb8844b731/Experiments/Meta/LiftFun.lean#L474-L482) introduces one supply before the collected lambda arguments. For a curried function, the point at which a closure is created can be observable.

```lean
fun x =>
  let y := coin
  fun z => add y z
```

Compare `Supply → A.L → (Supply → B.L → C.L)` with `Supply → A.L → B.L → C.L`. The first representation can allocate separately at each application stage. A flattened representation needs an account of which choices are captured at intermediate stages. Test a shared partially applied closure, two independently constructed closures and a choice between functions. Limit the current claim to the higher-order application patterns actually exercised.

### 1.5 Structural recursion in nested matches

The `List.unzip` experiment improves the original flattening rule. A nested matcher can become a mutual auxiliary when every recursive call below it consumes its own descendants. If a recursive call consumes a sibling, closure-based matchers can keep the call under the original structural match.

Exercise the remaining mixed case with a function such as

```lean
inductive Tree where
  | leaf
  | node (left right : Tree)

def example : Tree → Nat
  | .leaf => 0
  | .node .leaf r => example r
  | .node (.node a b) r =>
      example a + example b + example r
```

The nested left match recurses on its own descendants and on the right sibling. Try passing the sibling computation as a suspended argument to the auxiliary before implementing a general transformation based on `below`.

### 1.6 Syntax compatibility

Reserving `logic` can invalidate an existing `def logic := …` after importing Cleap. This conflicts with L1. Try a distinctive command keyword such as `logic_def` or test whether scoped syntax activated by `open scoped Cleap` can isolate the keyword. Include an import-only compatibility test before revising L1.

### 1.7 Identifier representation

The [experimental prelude](https://github.com/trbarbour/cleap/blob/2224eab2ff54a644020883a033a36dfb8844b731/Experiments/Prelude.lean#L19-L30) encodes children by extending a program path. [PR #10’s core](https://github.com/trbarbour/cleap/blob/495ea994c3e865f6957f44ee8a8ca4af9f0e9939/KicsLean/Core.lean) distinguishes `prog p` from `arg t i`. Adopt the latter during integration so the runtime can tell supply paths from constructor arguments. This distinction matters to the scope proofs.

## 2. PR #10 — Valuations and correctness proofs

### 2.1 Progress since step 2b

| Concern | Result at the reviewed revision |
|---|---|
| Invalid arbitrary maps in the denotation | Coherent valuations provide the semantic domain |
| Orphaned argument holes | Separate `arg` constructor |
| Out-of-scope alias targets | `WellScoped.targets` and regression tests |
| Cycles and traversal bounds | Decreasing ranks and W2 proofs |
| Agreement between `eval` and `sem` | S1 and simulation lemmas for the supported fragment |
| Nonempty symbolic answers | S3 under stated hypotheses |
| Per-round completeness and exhaustiveness | C1 and E under stated hypotheses |
| Cross-round duplicate suppression | Open |
| Sorts | Untyped valuations with type-specific decoding |

The [step 2c report](https://github.com/trbarbour/cleap/blob/495ea994c3e865f6957f44ee8a8ca4af9f0e9939/REPORT-2c.md) gives an instructive counterexample to agreement on arbitrary maps. If `y` aliases `z` and `x` aliases the nonexistent child of `y`, canonicalisation can redirect that child to the corresponding nonexistent child of `z`. A coherent valuation need not identify these inactive descendants. Requiring scope for alias targets addresses the problem raised in the previous review.

### 2.2 Rank-based termination

The proof separates acyclicity from the numerical fuel bound. First establish a rank decreasing along the relevant graph edges. Then compress the rank to a bound of `D.length`. This makes the justification for bounded walks explicit and should simplify later changes to the map representation.

### 2.3 Exactly what theorem E establishes

[`theoremE`](https://github.com/trbarbour/cleap/blob/495ea994c3e865f6957f44ee8a8ca4af9f0e9939/KicsLean/Completeness.lean#L987-L998) takes a refining program, an exhaustive round at fuel `n` and a later fuel `m ≥ n`. For each coherent valuation giving a semantic value at `m`, an answer in the earlier round represents that value under the same valuation. This connects semantic coverage to the operational stability result from step 2b.

Two substantial obligations remain.

**Merging decided variables.** [`MergeSpec` and `StepSpec`](https://github.com/trbarbour/cleap/blob/495ea994c3e865f6957f44ee8a8ca4af9f0e9939/KicsLean/Unification.lean#L413-L435) cover distinct canonical IDs whose constructors are already decided. The merge must preserve well-scopedness, characterise exactly the valuations satisfying the added equality, and succeed whenever a satisfying valuation exists. The brief permits deferring this recursive merge case. Ordinary queries can still encounter it.

**Goodness of programs.** [`Completes.Good`](https://github.com/trbarbour/cleap/blob/495ea994c3e865f6957f44ee8a8ca4af9f0e9939/KicsLean/Completeness.lean#L728-L745) includes obligations on guards. Their bindings must be well-scoped in every suitable map deciding the guard’s context. Syntactic scope alone cannot discharge this. Prove G9 for the Peano and Boolean unifiers, then establish preservation by the supported lifted functions. Until then, applying the theorem to a generated program requires additional evidence.

### 2.4 G9 testing conflates two failure modes

The [scope tests](https://github.com/trbarbour/cleap/blob/495ea994c3e865f6957f44ee8a8ca4af9f0e9939/KicsLean/Tests.lean#L814-L827) compare

```lean
(stepsScoped us).isSome == (mapAfter us).isSome
```

Suppose an inconsistent equation emits an ill-scoped binding list. The checked path rejects it for scope, while the ordinary path rejects it for inconsistency. Both return `none` and the comparison passes. Matching success patterns therefore cannot establish that every emitted list passed the scope check.

There is a second distinction. The [executable checker](https://github.com/trbarbour/cleap/blob/495ea994c3e865f6957f44ee8a8ca4af9f0e9939/KicsLean/WellScoped.lean#L203-L245) establishes the static `BindsWS` predicate. [`addBinds_spec`](https://github.com/trbarbour/cleap/blob/495ea994c3e865f6957f44ee8a8ca4af9f0e9939/KicsLean/Unification.lean#L578-L589) requires `BindsWS'`, which checks each next binding in the map built by earlier successful steps.

Use a test result that keeps the failure causes separate.

```lean
inductive BindingTestResult where
  | illScoped
  | inconsistent
  | success (D : DecisionMap)
```

Assert independently that well-formed generated equations never yield `illScoped`, including unsatisfiable equations. Also exercise the evolving-map condition by checking each binding and alias target in the current map before applying that binding. Stop the sequence at genuine inconsistency.

### 2.5 Untyped valuations and decoding

The new proofs narrow the earlier concern about sorts. Untyped terms and type-specific decoding suffice for the demonstrated Peano and Boolean fragment. The nonemptiness proof can use constructor zero with no arguments as a default for unresolved holes in those types.

That construction needs generalisation for types such as

```lean
inductive Box where
  | mk (n : Nat)

structure Point where
  x : Nat
  y : Nat
```

Neither type has a nullary constructor. Retain the untyped unifier for now and investigate type-directed construction of a model with suitable structured defaults before generalising S3.

### 2.6 Deduplicated search remains a separate obligation

[`searchRounds`](https://github.com/trbarbour/cleap/blob/495ea994c3e865f6957f44ee8a8ca4af9f0e9939/KicsLean/Search.lean#L545-L568) still suppresses answers based on `sameAs` for decision maps. An unrestricted program returning zero at fuel 1 and one at fuel 2 under the empty map loses its second value. Prefer a refining public iterative-deepening interface and an unrestricted single-round debugging interface.

For refining programs, prove the following chain.

1. On well-scoped maps, `sameAs` implies equivalent lookup behaviour.
2. Equivalent maps produce equivalent evaluation results.
3. Refinement preserves an earlier reported answer.
4. Suppressing the later answer preserves semantic coverage.

Theorem E currently covers the exhaustive round. The public accumulated list needs this additional argument.

## 3. Integration of the two PRs

Both PRs edit `doc/CHECKS.md`. Retain the experimental audit and the expanded runtime module list, then run CI on the combined revision. Their Lean libraries are deliberately separate. The next milestone should connect generated code to the runtime while keeping the hand-written definitions as references.

| Example | Property to demonstrate |
|---|---|
| `not` | Agreement of generated and hand-written lifts |
| `add` | Agreement on deterministic and nondeterministic inputs |
| `double` | Shared choices remain shared |
| `twoCoins` | Independent choices remain independent |
| `zip` | Multiple scrutinees preserve demand |
| `map` | Higher-order calls use supplies correctly |
| `unify` | Generated bindings satisfy G9 |

## 4. Recommended next steps

**Step 2d — core proofs.** Prove `MergeSpec`, G9 for Peano and Boolean unifiers, and preservation of `Good`. Strengthen the scope tests and prove completeness after cross-round duplicate suppression.

**Step 3y — transformation semantics.** Test beta reduction, captured partial applications, choices between functions, curried closures and mixed structural recursion. Resolve keyword compatibility and skeleton-name collisions.

**Step 3 integration.** Adopt the runtime ID type. Target the actual `KicsLean` library, compare selected generated definitions with the hand-written versions, generate refinement and scope proofs for simple cases, and extend the audit to integrated declarations.

Defer arithmetic theories and CHR until generated functions can participate in the verified search architecture.

## 5. Merge assessment

- **PR #9** meets the central experimental goal of recovering and automatically lifting existing Lean definitions. Investigate the sharing risks before treating this lifter as production-ready.
- **PR #10** establishes conditional denotational completeness for the supported fragment. The brief allows the deferred merge case. The required G9 proof remains outstanding, so carry that work forward explicitly.

## 6. Overall judgement

Cleap now has formal support for a total, kernel-checked runtime and experimental evidence for automatic transformation of imported Lean functions. The next critical test is whether generated code preserves the intended semantics of the source program. A proof about the runtime can faithfully describe a computation whose generator accidentally duplicated a choice. That is why the sharing regressions and the outstanding coverage proofs deserve priority.
