# Logic programming for Lean 4 via the KiCS2 transformation

Dec 12, 2026 · @Timothy Barbour

## Objective

Goal: a language that relates to Lean 4 as Curry relates to Haskell. That is Curry − Haskell + Lean: Lean's syntax and semantics unchanged, plus the minimum needed for functional logic programming, implemented with the KiCS2 transformation.

The extension is to be *definitional*: every new construct means a Lean term that the transformation produces, and Lean's kernel checks those terms. The meaning of a logic program is therefore stated in Lean and can be reasoned about in Lean.

Curry syntax is not a goal. Neither is anything Curry inherits from Haskell that Lean deliberately avoids, in particular unbounded recursion and laziness as part of the semantics.

The working assumption, from the objective: logic programming differs from functional programming mainly operationally (direction of data flow, search), so adding it need not change what a program declaratively computes. The section on meaning tests this and finds it true, with three refinements.

The design was reviewed on 2026-12-13 by a separate agent that had not seen how it was produced. Its claims about Lean were tested on Lean 4.25.0, and its corrections are reflected throughout.

On 13 December, a second independent review (Astra) and the report of the step 1–2 prototype (`doc/reports/REPORT.md` in the repository) were triaged against this design; their corrections are reflected throughout.

On 14 December, the report of prototype step 2b (`doc/reports/REPORT-2.md`) was reviewed. It led to the valuation-based denotation, the n-ary `choice` node and the corrected unification specification below.

On 14 December, the reports of step 2c and the step 3 experiments (`doc/reports/REPORT-2c.md`, `doc/reports/REPORT-3x.md`) and two further reviews (`doc/REVIEW-2B.md`, `doc/REVIEW-2C-3X.md`) were triaged. They led to the `@[logic]` surface without a reserved word, the sharing rules for lifting, and the tier defaults below.

## Requirements

See also the [proposed architecture principles](ARCHITECTURE.md) and [adoption plan](ADOPTION.md) for L13–L22, including the first source-semantics milestone for Q12.

Twelve requirements; every decision later in the doc names the ones it serves.

| Id | Requirement | Source |
| --- | --- | --- |
| L1 | **Conservative.** Every existing Lean program keeps its syntax, typing, meaning and performance. Logic features are opt-in, and no new reserved words are introduced. | Objective |
| L2 | **Minimal.** Add only choice, failure, logic variables, unification and encapsulated search. Reuse Lean's existing syntax and classes wherever they fit. | Objective |
| L3 | **Totality kept.** The transformation introduces no `partial`, `unsafe` or `partial_fixpoint` definitions. The only unbounded process is search, which is explicit and given a budget. | Objective: no unbounded recursion |
| L4 | **Declarative meaning in Lean.** Each logic computation denotes a set of answers, defined in Lean. Each lifted function provably agrees with its original on inputs that are known under a decision map. Search is sound with respect to the denotation and complete in the limit, except for answers labelled undecided. | Objective |
| L5 | **Call-time choice.** A shared variable takes one value in each answer. | Curry |
| L6 | **Demand-driven branching.** A choice nobody inspects never branches, and a logic variable is expanded only when inspected (narrowing), except inside rigid lifts, whose arguments are made known first (D20). | KiCS2 |
| L7 | **Search independent of evaluation.** Depth-first, breadth-first, iterative deepening and parallel search over the same evaluation. | KiCS2 |
| L8 | **Reuse of Lean definitions.** Existing computable Lean functions can be used in logic mode: structurally recursive ones with narrowing, others with their arguments made known first, which makes them strict in every argument (D20). | Objective: conservative extension of Lean, not a separate language |
| L9 | **Kernel-checked.** The transformation's output is ordinary Lean declarations, with no `implemented_by` or `unsafe`. | Objective: definitional extension |
| L10 | **Cost.** Code outside logic mode is unaffected (L1). Deterministic code inside logic mode runs close to plain Lean speed, to be measured. | KiCS2's determinism analysis |
| L11 | **Types and proofs stay deterministic.** Nondeterminism lives only in computationally relevant data. A type or index inside a logic definition may depend only on closed terms and on parameters declared deterministic. | Lean's logic |
| L12 | **Extensible constraint domains.** Primitive domains with equational theories are handled by constraint theories. A new domain is added as one more theory, without changing the transformation, the search or the existing theories. Initially: linear arithmetic over ℚ (which also covers linear constraints over ℝ) and quantifier-free linear integer arithmetic over ℕ and ℤ. | Primitives with equational theories (D9) |

## Meaning

A logic computation of type `α` cannot be a Lean term of type `α`. It denotes a set of answers in `α`, and Lean can define that set.

### Why not a plain term

Suppose `coin : Nat` were an ordinary term standing for 0 or 1, with `double x := x + x`. Lean proves `double coin = coin + coin` by unfolding. Under call-time choice they differ: `double coin` chooses once and gives {0, 2}, while `coin + coin` chooses twice and gives {0, 1, 2}.

An opaque `coin` would not make Lean inconsistent. The failure is that theorems Lean proves about `coin` would disagree with what execution produces, and `native_decide` could turn that disagreement into a proof of `False`.

So logic computations live in lifted types, written `L α` here. Inside them, referential transparency holds because each choice carries an ID from an explicit supply. `double (coin s)` and `let x := coin s; x + x` share one ID and agree. Two separate occurrences of `coin` draw different IDs, `coin s₁` and `coin s₂`, and are visibly different terms.

### The denotation

A valuation `σ` assigns a finite term to every ID: a branch to each choice ID, a constructor term to each logic variable, and later a value to each theory variable. It is coherent: if `σ` gives variable `i` a constructor with arguments, the argument holes `arg t i` have exactly those arguments. `sem σ t` evaluates a lifted value under a valuation. It is total and structural, needs no fuel, and gives a value, a failure or a cut. At a choice it follows branch k only when the valuation gives constructor k with the branch's arity, and fails otherwise, so a valuation that selects a branch satisfies the decision the search records for it. Then:

```latex
\mathrm{answers}(t) = \{\, v \mid \exists n\, \sigma.\ \sigma \text{ coherent} \wedge \mathrm{sem}_\sigma(t_n) = \mathrm{value}(v) \,\}
```

Here `t_n` is the program at fuel `n`. Decision maps are the search's partial descriptions of valuations. A map is valid when some coherent valuation satisfies all its entries; a cyclic binding such as `x =:= succ x` has none, so it contributes no answers. An answer is a value with open holes together with a map, and denotes its instances under the valuations that satisfy the map.

Defining answers over every decision map would be wrong. A map is only a list, and the prototype has a formal counterexample: under a cyclic map, `x =:= succ x; 1` evaluates to 1.

Taking the union over fuel is sound only if more fuel refines a result and never contradicts it. Lifted values carry an approximation order `⊑`: `cut` is below everything, constructors and choices are compared fieldwise with the same IDs, and `fail` is only below `fail`. Each lifted function comes with a generated lemma in argument-monotone form, `n ≤ m → x ⊑ x' → f.L n s x ⊑ f.L m s x'`, and evaluation either returns `cut` or is unchanged by refinement. The prototype proves these for all its functions; monotonicity in fuel alone would not compose across calls.

`eval D t` is the search's evaluator under a decision map. It requires a guard's bindings to be present in the map, not merely consistent with it; a missing binding counts as an undecided ID. It agrees with `sem σ t` for every valuation satisfying `D`, when D is well-scoped and t refers to an argument hole only under its parent's decision (proved for the prototype types).

**Search soundness** has two parts. Every instance of a reported answer is an answer; this needs only the agreement of `eval` and `sem`. And every reported answer has an instance, because its map is valid; this needs the unification specification (D10). Both parts are proved for well-scoped maps. The second uses a default ground term for each type, which the \[Nonempty α\] requirement on free guarantees exists (Q15). A witness at the outer type is not enough: narrowing offers every constructor, so every type reachable through constructor fields must have a finite ground value, or a branch with no ground instance (a `cons` of `List Empty`) can produce an answer. The generator checks this at each `free` and rejects the type otherwise (`Cleap/Meta/Admissible.lean`).

**Exhaustiveness theorem (proved, conditionally):** take a program that refines with fuel, `P n s ⊑ P m s` whenever `n ≤ m`, which programs built from lifted functions satisfy by their generated lemmas. A round with no narrowing cut is repeated exactly by every later round with the same node budget (proved in the prototype). If the round is exhaustive, then at every larger fuel, every value obtained under a coherent valuation `σ` is an instance of a reported answer whose map `σ` satisfies. The stronger reading, that every such value is itself reported, is false once answers can contain unbound variables; the prototype has a formal counterexample for that too. The theorem holds per exhaustive round, for good programs (see the well-scoped maps under Lifted types). Step 2d proved the merge case of unification and that the unifiers emit well-scoped bindings and preserve goodness. It also proved the result for the deduplicated list accumulated across rounds by `Refining.search` (E2, `Refining.search_complete`), with no remaining hypothesis on unification. These results hold for the prototype types `N.L` and `Bool.L` and for programs proved good. Generated types and generated code don't yet come with the instances and goodness proofs (step 3i), and structured default ground terms are still pending (Q15).

`answers` is defined on the transformation's output, so search soundness alone says nothing about whether the transformation is right. Each lifted function that has a plain original (an existing definition, or a logic definition without choice, failure or free variables) gets a generated adequacy theorem on arguments known under a decision map: for every `D`, if `eval D x = value (embed v)`, then `eval D (f.L n s x)` is `value (embed (f v))` or `cut`, and is the value for all large enough `n`. This covers choices, variables and guards in arguments, and rules out a lift that is correct only on plain inputs. For the remaining logic definitions, and for behaviour on partial arguments, the lifted declaration and its tier are the meaning until a reference semantics exists (Q12).

With constraint domains (L12), one answer is a substitution plus the constraints left over, such as `x > 2` over ℚ. It stands for a possibly infinite subset of `answers(t)`. An answer whose constraints were never decided may denote the empty set, and is labelled as undecided.

`answers` is defined for data types only. Search results of function type are not allowed (D27).

### Testing the working assumption

The assumption holds: direction of data flow and search order don't change `answers(t)`. Three refinements:

1. **Call-time versus run-time choice is semantic, not operational.** It changes the answer set: `double coin` gives {0, 2} under call-time choice and {0, 1, 2} under run-time choice. This design fixes call-time choice (L5).
2. **Search order changes cost and the order of answers, not which are found.** Each fuel round produces a finite tree, since it is a well-founded inductive value with finite branching. So every strategy finishes each round, and all strategies are complete in the limit over rounds. A node budget is still needed for feasibility; when it binds, the round is flagged, and completeness in the limit is claimed only for breadth-first search or a budget that grows with the rounds.
3. **"No answer" is only knowable for finite search spaces.** The result says which case applies: whether fuel cut a branch, whether the node budget did, and whether a solver left anything undecided (D12). Negation as failure is sound only in the exhaustive case.

### Strict evaluation doesn't change the meaning

Failure is a value (a `fail` node), not an exception. So a failure nobody inspects doesn't propagate: `(fun _ => 1) failed` gives 1 in Lean, as in lazy Curry. Because every evaluation step terminates (L3), there is no non-terminating argument for strictness to expose. Answer sets therefore agree with Curry's lazy semantics on the first-order total fragment. This holds for tier 1 lifts; tier 2 lifts are strict in every argument (D20).

Strictness affects cost. Arguments nobody uses are still evaluated, such as an expensive tail in `first (1 :: expensiveTail)`. Suspended `choice` children are not memoised, so a child forced by several consumers is recomputed each time, a sharing loss KiCS2 doesn't have. The prototype measured the alternative: `Thunk` children were 2.4–2.9× slower with up to 6× the peak memory, so suspensions stay plain functions, measured as `Unit → T` (D4).

## Strictness and termination

Laziness is not needed. Each job KiCS2 gave to Haskell's laziness has a strict, total replacement, and narrowing fuel keeps every lifted function structurally recursive. These claims were tested on Lean 4.25.0.

| What KiCS2 used laziness for | Replacement in Lean |
| --- | --- |
| Branching only on demand | Unchanged: a `choice` node is a value, and it branches only when a `match` inspects it (pull-tabbing works the same under strict evaluation). |
| Not computing both alternatives up front | A `choice` node holds its alternatives as a function, `choice i ars (alts : Nat → T)`, so an alternative is computed only when selected (D2, D4). |
| Infinite generators standing for logic variables | A `hole id` constructor, expanded one constructor level at a time when inspected. |
| Infinite search spaces | Rounds of increasing fuel; a `cut` node marks where a round ran out. |
| Infinite user-written generators such as `nats = 0 ? map succ nats` | Excluded. Lean rejects them as non-terminating; that is L3 working as intended. |

### The one obstacle: expanding a hole is corecursion

Pull-tabbing a choice is structural recursion. Recursing into `alts k` from `choice i ars alts` is accepted, because Lean treats applications of function-typed fields as structurally smaller. This was confirmed for plain, mutual, nested and indexed types with `Unit → T` fields, and for a Peano type with the n-ary node.

Expanding a hole is not. In `isEven (hole i)`, the hole becomes `zero` or `succ (hole i')`, and the function then recurses on `succ (hole i')`, which is not smaller than `hole i`. Lifted functions that narrow are corecursive, so Lean rightly rejects them. Three ways out:

1. **`partial` or `partial_fixpoint`.** Rejected by L3. `partial_fixpoint` is kernel-checked, but it models possible non-termination as `none` for `Option`-like results, which is the unbounded recursion the objective excludes. It also can't help: an inductive result can't hold the infinite tree narrowing produces.
2. **Restart.** A lifted function returns `need i` on reaching a hole, and the search driver instantiates the hole and reruns the query from the top. Total and simple, but each expansion repeats all the work done before it.
3. **Narrowing fuel (chosen).** Fuel is the outer structural recursion. Each level is the original structural recursion, given the next level for the `hole` case and the current level of every lifted function it calls:

```lean
-- g: the original body, lifted. It recurses structurally on its own argument,
-- calls other lifted functions at level lvl, and uses k on a hole.
def g (lvl : Nat) (k : T.L → R.L) : T.L → R.L := …

def f : Nat → T.L → R.L
  | 0,     x => g 0 (fun _ => .cut) x      -- budget spent: a hole expands once, into `cut` children
  | n + 1, x => g (n + 1) (f n) x
```

Lean accepts this pattern as structural, axiom-free and reducible by `rfl`, including for recursive, mutually recursive and cross-calling functions. Two transformations are needed first:

- **Every `match` on something other than the function's structural argument gets its own fuel-indexed auxiliary matcher.** Pull-tabbing recurses on the scrutinee, so the recursion must be structural on it. The matcher receives its branches as closures, so recursive calls stay under the outer structural match (tested on `zip`).
- **A nested pattern becomes a mutual auxiliary only if every recursive call below it is on its own sub-fields**, counting calls inside `match` scrutinees: `half (succ (succ n))` becomes `half (succ m) = half₂ m`. A recursive call on a sibling is passed to the auxiliary as a suspended argument built in the caller. Every other inner match becomes a fuel-indexed matcher with closure branches. Otherwise Lean silently falls back to well-founded recursion, whose results are irreducible. (Tested on `half`, `List.unzip` and a tree function recursing on both a nested field and its sibling.)

Consequences of fuel:

- **Totality is structural**, given the two transformations, so definitions stay kernel-reducible (L3, L9).
- **Fuel bounds each call chain, not each search path.** In `f (h x)`, both `h` and `f` get a full budget. So round sizes can grow faster than geometrically, and the cost of iterative deepening is an open measurement (Q2).
- **Code outside logic mode never touches fuel.** Inside logic mode, every lifted `match` may meet a hole and needs `k`.
- **Each answer is reported once**, in the first round that finds it (D23). Answers are found again in every later round, so the search filters them by decision path; IDs are stable across rounds while constraints are bindings (D23). The search stops at the first round with no narrowing cut and nothing undecided, when the node budget per round is constant; later rounds would repeat it. The iterative search takes a program together with its refinement proof, since dropping a later answer with an equal map is justified only by refinement; for other programs only the single-round search is offered.
- **`cut` nodes report exhaustiveness.** A round that met no `cut` in any inspected position, including inside fully normalised answers, explored the whole space. A `cut` in a position nobody inspects is ignored.
- **The search driver takes an explicit budget.** Looping forever over increasing budgets is left to the user's own `partial def main`, an existing Lean feature the transformation doesn't use (L3).

## The transformation adapted to Lean

A logic definition is an ordinary `def` marked `@[logic]`, written with plain Lean types and syntax, as in Curry, where every type is implicitly nondeterministic. An elaborator registered for Lean's own declaration syntax takes such definitions before the stock one, and likewise Lean's `mutual` blocks whose members are all marked. So `logic` is never a reserved word, and nothing plain-typed is declared at the public name: no public `coin : Nat` exists (see Meaning). The definition is elaborated at its plain types into a skeleton, which the lifting pass turns into the public lifted declaration.

```lean
@[logic] def coin : Nat := 0 <|> 1
@[logic] def double (x : Nat) : Nat := x + x

#eval search (fuel := 8) (double coin)    -- answers [0, 2], exhaustive
```

Tested: `def logic := 1` and binders named `logic` still work, `@[logic, simp]` keeps `simp`, and `@[logic] theorem` is rejected with a message. Each declaration in an importing file costs one cheap attribute check. If the mechanism proves fragile, the fallbacks are a keyword scoped to a namespace, then a distinct token such as `logic_def`; reserving `logic` globally is a last resort.

### Elaboration

- **Placeholders.** Inside a logic definition, `a <|> b` elaborates to `Logic.choice n a (fun _ => b)`, where `n` is a site number unique to the occurrence, inserted by a scoped macro rule. (A scoped elaborator is never consulted, because the core macro for `<|>` expands first; tested.) `Logic.choice` is an `opaque` constant with a left-returning implementation, so it never unfolds during elaboration and distinct occurrences are not definitionally equal. (Tested: with a transparent definition, `decide` proves facts about a skeleton that the lifted program doesn't satisfy; with the opaque constant it can't.) `Logic.failed` and `Logic.free` are `noncomputable opaque` constants requiring `[Nonempty α]`, so `failed` at an empty type such as `Empty` is not expressible, a stated restriction. Skeletons are declared `noncomputable`; they are never executed.
- **Scoped, so conservative.** Outside logic definitions, `<|>` elaborates exactly as before (L1; tested). Inside, every `<|>` is logic choice, including on `Option` and other `Alternative` types.
- **No proof from a skeleton is trusted.** Even with opaque placeholders, `coin = coin` is provable in a skeleton while the lifted occurrences are independent. Lifting erases every proof term, and each obligation it discharged is re-established on the lifted value by a run-time check from its `Decidable` instance (D20, D21), or the definition is rejected. A type or index inside a logic definition may depend only on closed terms and on parameters declared deterministic; a placeholder or logic variable in a type is rejected.
- **The skeleton.** Lean checks its termination like any definition, which identifies the structural argument the lifted version recurses on. Skeletons live under the reserved namespace `LogicSkel`, and an environment extension maps each public name to its skeleton and its lift.
- **Names are resolved by Lean itself.** While a body is elaborated, every visible logic definition has a temporary plain-typed stub at its public name; afterwards the environment is restored and references are renamed to the skeleton. Lean's own priority among namespaces, root declarations and local variables therefore applies, and messages show the user's names. Tested for single terms; recursion, mutual groups and cost are to be confirmed (Q13). Until then, a logic definition may not reuse a name that resolves to a plain declaration.
- **Lifting replaces every placeholder** with the lifted construct, supplying IDs from the supply. `<|>` suspends only its right operand; lifting suspends both.

### Surface

- **Choice:** `a <|> b`.
- **Failure:** `failed`.
- **Logic variables:** `let x : α := free` (Q3).
- **Equality:** Lean's own `==`, lifted from the type's `BEq` instance, narrows by enumeration. `=:=` unifies without enumerating (D10).
- **Sequencing:** `c &> x` gives `x` once the constraint `c` holds, as Curry's `&>`; examples write it `guard (c); x`.
- **Rule semantics:** Lean's `match` stays first-match (L1). Nondeterministic rule groups are written with `<|>` between alternatives.
- **Name resolution:** inside logic code, a name `f` refers to its lifted form `f.L`, according to its declared tier (D20). Generated names avoid Lean keywords: a generated `f.show` would not parse.
- **Declarations for existing code:** `attribute [logic_narrowing] f` (tier 1), `attribute [logic_rigid] f` (tier 2), and `deriving Lifted` or `deriving instance Lifted for T` for types. None of these introduces a reserved word (tested).

### Lifted types

Each inductive type gets a generated lifted type: the original constructors with lifted fields, plus five more.

```lean
inductive List.L (α : Type) where
  | nil
  | cons (head : α) (tail : List.L α)          -- α is itself a lifted type
  | choice (i : ID) (ars : List Nat) (alts : Nat → List.L α)
      -- branch k for k < ars.length; ars[k] = arity of its constructor
  | fail
  | hole (i : ID)                              -- logic variable; owns the IDs below i
  | guard (g : ID) (c : Constraint) (x : List.L α)   -- constraint, asserted once per path
  | cut                                        -- fuel ran out here
```

A program choice `a <|> b` has `ars = [0, 0]`. Narrowing a hole lists one branch per constructor, so types with one or many constructors need no special case. The function field is the suspension (D4). The choice must carry the arities itself: a choice lives at the result type of the function that narrowed, not at the hole's type, so no per-type table could supply them.

`Constraint := bind (bs : List (ID × Decision)) | atom (a : Atom)`, where `Decision := ctor (index arity : Nat) | alias (j : ID)`. `=:=` on inductive types produces `bind` and never expands a hole, so it takes no fuel; theories produce `atom`. A unifier passes a continuation, so that a constructor's arguments are unified in turn, and it emits a parent's binding before its arguments' bindings.

The search keeps bindings at canonical IDs. The arity in a `ctor` decision comes from the choice node that narrowing built, or from `=:=`. Aliasing two decided variables requires equal index and arity and aliases their argument holes pairwise. Both entries stay, so equal value does not mean equal canonical ID, and a binding guard holds exactly when adding it leaves the map unchanged. An occurs check runs when an undecided variable is aliased.

Maps are kept well-scoped: distinct keys; an argument entry only under a parent decided with enough arity; alias targets likewise in scope; and some rank decreasing along alias and argument edges, so there are no cycles. A guard's bindings must be well-scoped in the map as it stands after the bindings before them. A program is **good** when its terms are scoped and its guards satisfy this in every well-scoped map that decides their context; generated code must come with that proof (D22). Maps built by arbitrary sequences of bindings need not be well-scoped: they can hold orphaned or contradictory entries (tested).

**Specification, proved, including the merge of two decided variables (step 2d, `mergeSpec`, `addBinds_spec`):** adding the bindings of `a =:= b` succeeds exactly when some valuation satisfying the map makes `a` and `b` equal; the valuations satisfying the result are exactly those; and every well-scoped map is satisfied by some valuation. Binding constraints are idempotent, so they need no record of asserted guards.

**Operand-level meaning, proved for `N.L` and `Bool.L` (`KicsLean/Equality.lean`).** The map specification above characterises the solutions of the binding list `=:=` emits; separately, under every coherent valuation, `a =:= b` means `true` exactly when both operands mean the same ground term, never means `false`, and is cut only when an operand is cut (`unify_true_iff`, `unify_ne_false`, `unify_cut`). When both operands evaluate to decoded values `x` and `y`, it means `true` if `x = y` and fails otherwise (`unify_sem`). The value premises are needed: under an ill-typed coherent valuation `hole i =:= hole i` succeeds though `hole i` decodes to nothing (`selfUnify_illTyped`).

A variable bound by `=:=` and inspected later is narrowed on its own ID, and the decision map selects the branch; this consumes one fuel level.

A class `NonDet α` provides `choice`, `fail`, `hole`, `guard` and `cut` at polymorphic types, as KiCS2's class of the same name does. Polymorphic lifted code takes `[NonDet α]` and a normalisation instance for its element types; narrowing a `List.L α` hole builds a hole of the element type. Indices of indexed families stay unlifted (D26). Primitive numbers have their own representation (D9, Constraint domains).

With the n-ary node, the stock `inductive` command generates `SizeOf` for nested lifted types such as `Tree.L` with a `List.L Tree.L` field; nothing is turned off (Q5, tested).

### Lifted functions

Each `match` gains alternatives for the new constructors:

```lean
def not.L (k : Bool.L → Bool.L) : Bool.L → Bool.L    -- k = next fuel level
  | .false        => .true
  | .true         => .false
  | .choice i ars alts => .choice i ars (fun j => not.L k (alts j))
  | .fail         => .fail
  | .cut          => .cut
  | .hole i       => narrow i k                      -- expand one level, continue with k
  | .guard g c x  => .guard g c (not.L k x)
```

A lifted function type takes the supply at application: `A → B` lifts to `Supply → A.L → B.L`, as with KiCS2's nondeterministic functions. A closure that captured a supply would reuse its IDs on every call, so `let f := fun _ => coin; f () + f ()` would give {0, 2} instead of {0, 1, 2}. A choice between functions takes its ID when the choice is built and is eta-expanded, and values a closure captures keep their IDs. That is exact for observation by application, which is all Lean allows (D27).

A lift is determined by a function's definition, not its value: two provably equal functions can have lifts that differ on failing or undetermined arguments. A function received as an opaque value from plain Lean can only be used rigidly.

**Lifting preserves sharing.** A source application `(fun x => b) a` lifts to `let x := a; b`; it is never beta-reduced. Only administrative lambdas introduced by matcher elaboration may be reduced, and only when their argument is a variable. An under-applied function binds the arguments it has before building its closure, so `let f := add coin` holds one coin. A function takes one supply per group of lambdas in its definition, so a definition that makes a choice and then returns a function allocates that choice once per outer application. A function that receives or passes on a function takes a supply. A function value fixes its fuel level where it is created.

The step 3 experiments' lifter broke the first two rules, and the duplication was confirmed by running it. These are required regressions:

- `(fun x => add x x) coin` gives 0, 2;
- `let f := add coin; (f 0, f 0)` gives equal pairs only;
- `(fun x => (x, x)) coin` gives equal pairs;
- `(fun _ => 1) failed` gives 1.

### Lifting existing definitions

Existing Lean definitions are lifted in three tiers (D8, D20, D21). The tier is part of a function's meaning in logic mode.

| Tier | Applies to | How | Behaviour |
| --- | --- | --- | --- |
| 1. Narrowing lift | Structural recursion over non-dependent data | Lifted from the definition's case tree, with nested patterns flattened | Full narrowing; lazy in arguments it doesn't inspect |
| 2. Rigid lift | Every other computable function, including well-founded recursion | A generic combinator makes the arguments known under fuel (enumerating holes, `cut` when spent) and calls the original unchanged. Proof arguments come from `Decidable` instances at run time; a false obligation is `fail`. | Strict in every argument: a failure or unbound variable in an argument the function ignores still fails or is enumerated. Answers are a subset of what tier 1 would give. |
| 3. Rejected, with a message | Undecidable proof obligations, a logic value needed as a type index, type-valued or universe-polymorphic computation, `IO` and `ST` code | — | — |

Tier 2 was tested on `Nat.gcd` (well-founded) and on division with a `b > 0` precondition; both are accepted, and the combinator adds no axioms (the gcd example shows only `propext`, inherited from `Nat.gcd` itself). It gives L8 for most of the library from the start, at the price of strictness.

**Declaring the tier.** A function's tier is fixed by an explicit, inspectable declaration, the attributes `logic_narrowing` (tier 1) and `logic_rigid` (tier 2), and is recorded in the environment. A logic definition is always tier 1. An existing definition with no declaration is tier 2; the library declares tier 1 for the core list functions. A failed tier 1 derivation records no tier. The tier is never chosen silently from the recursion form: a library refactoring from structural to well-founded recursion would then change a logic program's answers. Changing a function's tier silently is allowed only with a proof that both lifts have the same answers on the calls concerned. For well-founded recursion lifted in tier 1, fuel also bounds recursion depth, for those functions only.

Proof-carrying types lift to their carriers, so lifted code never contains proofs:

- `Fin n` becomes an integer variable with atoms `0 ≤ x < n`; `n` must be known.
- `{x // p x}` and structures with Prop fields become their data fields, with one guard per Prop field, taken from its lifted `Decidable` instance, at every construction and at `free`. A field without a liftable decision procedure makes the type tier 3. A ground lifted result converts back to the original type by re-running those decisions.
- `Decidable p` becomes the lifted `Bool`, and `if h : c` becomes a match on it with `h` erased.
- Core instances on ℕ, ℤ and ℚ (`=`, `==`, `Nat.beq`, `<`, `≤`) are a hand-written table producing theory atoms. A lifted `==` means the instance's function, which need not be equality.

Every lifted function gets a generated fuel-monotonicity lemma in argument-monotone form, and every one with a plain original also gets an adequacy theorem on arguments known under a decision map (see Meaning). For tier 2 the adequacy theorem is nearly immediate.

### Supply and IDs

- **Three kinds of ID:** `ID := prog (p : Path) | arg (t : Nat) (i : ID) | solver (n : Nat) (p : Path)`. Program choices and variables use `prog`. Argument hole `t` of variable `i` is `arg t i`, never a path extension, so a supply ID can't be mistaken for one. Variables created by solvers use `solver`, numbered by a per-branch counter (D13).
- **A logic variable owns its argument holes.** Its constructor choice is recorded at its own ID and its argument holes are `arg t i`. Without that separation they collide with supply IDs: in a prototype, `add (hole 1) (coin 3)` lost an answer when the coin's decision was read as the hole's constructor.
- **Paths are shared cons-lists with a cached hash.** Splitting a supply is O(1) and lookups are O(1) expected. Path numbers would grow with call depth, making each split and lookup cost linear in depth.
- **The same supply may serve both children of a pull-tabbed choice**, since the branches are exclusive.
- **Functions receive the supply only if the determinism analysis says they can create choices or variables** (L10). A function with a function-typed parameter counts as able to, and so does one that only passes a function on.

### Search

`search (fuel := k) (strategy := .bfs) t` runs rounds at fuel 1, 2, 4, … below `k`, then `k` itself, and stops at the first round with no narrowing cut and nothing undecided (D23). Each branch carries a persistent `Branch` value: the decision map, with bindings at canonical IDs (D10); the atom log; the set of active atoms; and per-theory solver caches. Answers are resolved through the decision map before they are reported: a `hole i` inside an answer may already be decided. Resolving a decided variable is not structural on the term; it runs under a bound of the map's size plus one, which suffices because bindings are acyclic. The result lists one derivation per decision path, each an answer with its map, together with the three flags (D12).

Encapsulated search inside logic code follows Curry's set functions (D24). Parallel search forks at choice nodes and merges in tree order (D25).

## Constraint domains

Primitive domains are handled by constraint theories. A theory never changes a branch directly: it proposes steps, and the search applies a step only after the theory's small, verified checker accepts it. Adding a domain means adding one theory, with no change to the transformation, the search or other theories (L12).

ℚ does have constructors, but narrowing alone is not enough for it. Lean's `Rat` carries proof fields (non-zero denominator, lowest terms) that can't be narrowed (L11). The Stern–Brocot tree, though, gives every positive rational a unique finite path of left and right steps, so ℚ narrows like binary ℕ and is complete in the limit. What narrowing can't do is finish: it never proves `x < x` unsatisfiable, and it produces an answer set such as `x > 2` one value at a time, forever. A linear solver decides the first and describes the second as one constraint.

ℝ is different. It is uncountable, so most reals have no finite constructor term, and Mathlib's `ℝ` is noncomputable. Logic mode therefore works over ℚ. For linear constraints with rational coefficients, satisfiability over ℚ and over ℝ coincide, so this also decides linear real constraints.

### Representation of numbers

A known number is kept as a native value; an unknown one is a term of its theory over logic variables:

```lean
inductive Nat.L where
  | det (n : Nat)                         -- known: native arithmetic, full speed
  | lin (e : LinExpr)                     -- unknown: linear expression over variables
  | nonlin (t : Term)                     -- nonlinear, until a factor is narrowed
  | choice (i : ID) (ars : List Nat) (alts : Nat → Nat.L)
  | fail
  | guard (g : ID) (c : Constraint) (x : Nat.L)
  | cut
```

- **Matching keeps Lean's unary pattern structure.** A `match` on `0` / `n + 1` over an unknown `e` becomes a choice between `guard (e = 0)` with the zero branch and `guard (e ≥ 1)` with the successor branch applied to `lin (e − 1)`. The solver does the work that narrowing would do. Recursion on a known number runs in an auxiliary function that is structural on the native `Nat`; recursion on an unknown one goes through fuel, like a hole. Not yet tested.
- **Comparisons** on unknown values, such as `x ≤ 3`, become a choice between `guard (x ≤ 3)` with `true` and `guard (x > 3)` with `false`. So `if` works unchanged, and branches only when inspected (L6).
- **Every ℕ variable, including solver-created ones,** gets the atom `x ≥ 0` when it is created.
- **Truncated subtraction `x − y` on ℕ:** a fresh `z`, and a choice between `guard (x = y + z)` and `guard (x < y ∧ z = 0)`.
- **`x / k` and `x % k` for a literal `k > 0`:** fresh `q` and `r` with `x = k·q + r ∧ 0 ≤ r < k`, without a split. `k = 0` follows Lean's conventions (`x / 0 = 0`, `x % 0 = x`). A non-literal divisor is nonlinear and is narrowed first.

Binary narrowing for ℕ and ℤ, and Stern–Brocot narrowing for ℚ, remain as labeling strategies for nonlinear terms, not as representations.

### The extension point: checked steps

Every effect a solver can have on a branch is one judgement: the asserted atoms Γ entail ∃ fresh ȳ. A₁ ∨ … ∨ Aₙ, where each Aᵢ is a list of atoms.

- **n = 0** closes the branch: a refutation.
- **n = 1** derives atoms. A deduced binding is a derived equality atom `x = t`.
- **n > 1** is a case split: a CHR∨ body, a disequality split, labeling.
- **Fresh variables** introduce existentials; **removals** replace atoms that the step's alternatives make redundant.

```lean
structure Step where
  fresh   : List Sort           -- new variables, referred to as Term.fresh k
  alts    : List (List Atom)    -- [] closes, [as] derives, more splits
  removes : List AtomId         -- active atoms this step replaces
  cert    : Term                -- theory-specific justification

structure BranchView where       -- read-only; solvers never see Branch itself
  decisions : DecisionMap
  atoms     : List (AtomId × Atom)   -- the active atoms

structure Theory where
  tag        : Name
  State      : Type                                         -- untrusted cache: indexes, history
  init       : State
  propagate  : (fuel : Nat) → BranchView → State → Atom → State × List Step
  wake       : (fuel : Nat) → BranchView → State → ID → Term → State × List Step
  check      : (fuel : Nat) → BranchView → State → Verdict   -- sat with a model, a closing Step, or unknown
  entails?   : BranchView → Atom → Option Bool                -- advisory only
  denote     : Atom → Env → Prop
  checkStep  : List Atom → Step → Bool                       -- trusted
  sound      : ∀ Γ s, checkStep Γ s = true → Entails Γ s
  checkModel : List Atom → Model → Bool                      -- trusted
  modelSound : ∀ Γ m, checkModel Γ m = true → Models m Γ
```

`Entails Γ s` means: every valuation satisfying Γ extends, on the fresh variables only, to one satisfying some alternative; a step with `removes` must justify an equivalence, so the removed atoms follow back. Atoms in a step refer to its fresh variables by index (`Term.fresh k`, `k < fresh.length`), each with its declared sort, and the search substitutes newly allocated solver IDs, so a solver can't capture an existing variable.

The search owns the `Branch`: decision map, atom log, active atoms, solver-variable counter, and each theory's `State`. Solvers read a `BranchView` and can't write. The search checks each proposed step with the theory's `checkStep`, and only then applies it:

- **Derived equalities** go into the decision map at canonical IDs (D10). Every other theory is then woken with the binding.
- **Splits** become `choice` nodes with solver-namespace IDs, so strategies and call-time choice apply unchanged.
- **Fresh variables** get solver-namespace IDs from the branch's counter. This is deterministic, because the order of assertions along a path is fixed by the tree. Each owns its ID subtree, so program code can narrow it if it escapes through a binding.
- **Removals** take atoms out of the active set, never out of the log. The invariant "log ⇔ ∃ȳ. active atoms" is proved once, for the search.

Search soundness is then one theorem over `checkStep` and `checkModel`, for any solver. A `sat` verdict counts only after `checkModel` accepts its model, and a model is a witness of non-emptiness, never used to bind variables. So a buggy solver can only make the search slower or less complete.

**Atoms are first-order.** `Term := var | fresh | int | rat | app (f) (args : List Term)` and `Atom := {theory, pred, args}` stay in `Type`, so lifted types do too. `Theory` itself is in `Type 1`, which is harmless because it lives in the search's state, not inside lifted values. An atom means its theory's `denote`, selected by tag, and tags are unique. An atom with an unknown tag, or one its theory's decoder rejects, stays in the log and marks the answer undecided. Theories register by tag in an environment extension (L12). `=:=` on inductive types doesn't go through atoms: it produces bind constraints on IDs, as in KiCS2.

**Guards carry IDs.** Pull-tabbing copies nodes, so in `x + x` with `x = guard g c v` both operands carry the guard. Binding constraints are idempotent and need no record. For atoms, the search asserts each guard ID once per path, since a multiset store, as in CHR, would otherwise count `c` twice.

**One budget, and presentation.** The whole propagation loop (steps, wake-ups, fresh variables, solver splits) draws on one per-branch budget, and a propagation step that would only re-derive atoms already in the log, removing nothing, is dropped. Closing steps, splits and removals are always applied. When the budget runs out, the remaining work stays in the log and the answer is undecided. An answer is shown as the raw substitution and active atoms; a theory's simplified form is shown beside it unless the theory certifies the two equivalent (Q8).

### Initial theories

| Theory | Domain | Decides | Refutation certificate |
| --- | --- | --- | --- |
| Linear rational arithmetic | ℚ, and linear constraints over ℝ | Linear equalities, inequalities and disequalities (a disequality is a split into `<` or `>`) | Farkas certificate: a non-negative combination of the constraints yielding a false constant inequality, such as `0 < 0`; checked with a linear number of arithmetic operations (coefficient size matters) |
| Quantifier-free linear integer arithmetic | ℕ and ℤ | Linear constraints over integer variables, given enough fuel; otherwise `unknown` | A cutting-plane derivation ending in `0 ≤ −1`, from four rules (below) |

The integer theory's certificate rules, each with a few-line soundness proof:

1. A non-negative integer combination of earlier inequalities.
2. Division with rounding, for g > 0: from `Σ aᵢxᵢ ≤ b` with `g = gcd(aᵢ)`, derive `Σ (aᵢ/g) xᵢ ≤ ⌊b/g⌋`.
3. An equality whose coefficients' gcd doesn't divide its constant is false. This refutes `2x − 2y = 1` in one step, a case where branch-and-bound alone never terminates.
4. A branch `x ≤ c ∨ x ≥ c + 1`, with a sub-refutation for each side.

The checker is linear in the size of the certificate, and the format doesn't depend on the solver: simplex with branch-and-cut and Omega-style elimination can both produce it. Lean's own `omega` tactic is not a model for completeness: its source notes that it is not yet a full decision procedure.

### Outside the theories

- **Nonlinear terms** (`x * y` with both unknown): narrow one factor until the term is linear, with binary labeling over ℕ and ℤ and Stern–Brocot labeling over ℚ. Complete in the limit under a fair labeling order; a constraint with no solution, such as `x * x = 2` over ℚ, runs until the budget cuts it.
- **Mixing theories:** equality is the only shared language. Each variable belongs to one theory, fixed by its type, so exchanging equalities is enough for now. Casts such as `(n : ℚ)` for an integer `n` are not supported yet (Q7).

### CHR as a way to implement theories

A theory can be written as Constraint Handling Rules instead of as a native solver. The CHR engine is ordinary compiled Lean that proposes checked steps, so existing solvers port by translating their rules and proving one lemma per rule (D17).

| `Theory` field | CHR counterpart |
| --- | --- |
| `State` | Indexes and the propagation history only; the constraint store is the search's set of active atoms |
| `propagate`, `wake` | Apply rules to a fixpoint, with fuel (CHR programs need not terminate), emitting one step per rule application |
| `checkStep` | Replays one rule application from its certificate: rule index, matched constraint identifiers, substitution |
| `check` | A closing step when the store derives `false`; `sat` only for solvers whose solved forms are proved satisfiable; otherwise `unknown` |
| `Step` with `fresh > 0` | Existential variables in a rule body |
| `Step` with several alternatives | CHR∨ bodies and labeling |
| Derived equality atoms | Built-in tells (`X = t`) in rule bodies |

**One lemma per rule, proved once in Lean.** A simpagation rule `Hₖ \ Hᵣ <=> G | B` (kept heads `Hₖ`, removed heads `Hᵣ`) needs `Gₗ → (Hₖ ∧ Hᵣ ↔ ∃ȳ. Hₖ ∧ B)`, where `Gₗ` is the logical part of the guard and `ȳ` are the body's fresh variables. A propagation rule `Hₖ ==> G | B` needs only `Gₗ → (Hₖ → ∃ȳ. B)`. A guard like `nonvar(X)` has no formula reading, so the lemma quantifies over `X`'s constructors instead.

**The engine splits into an untrusted and a trusted part:**

- **`findMatch`, untrusted:** indexing, rule order, and steering by guards such as `var(X)`.
- **`applyChecked`, trusted:** confirms that the matched heads are among the search's active atoms and the logical guard holds, then emits the body as a step.

A simplification or simpagation step lists the atoms it removes, and the search, not the solver, keeps the active atoms. Refutations need only the log, which never shrinks. The search's invariant "log ⇔ ∃ȳ. active atoms", proved once, justifies presenting the active atoms as the answer. A later compiled CHR needs no new proofs: it emits the same certificates, and the plain `applyChecked` replays them.

Soundness doesn't depend on confluence. Detecting unsatisfiability, the canonical form of answers and the exhaustiveness flag do.

### Meta-logical guards

The solver is plain Lean code that receives the decision map and the store as data, so `var(X)` is a pure function of the decision map. No impure primitive is needed anywhere.

With checked steps, a guard only chooses which steps get proposed. A step is accepted only if the rule's lemma, which uses the guard's logical part alone, justifies it. So any guard, including `var`, `nonvar` and `==`, may be used for steering, and soundness never depends on its operational value.

A rule that commits to a default *because* a variable is unbound, such as `var(X) | X = 0`, has no provable lemma, so it can't be registered. It is written as a disjunction instead (`X = 0 ; X ≠ 0`), which becomes a split.

Logic mode gets no meta-logical primitives (D18). Strategies, fuel monotonicity and deduplication across rounds all need evaluation to be monotone in the decision map: extending it never changes a value already produced. `var` violates that by definition. Users see constraints only as ordinary lifted predicates, which add guards (tell), plus the `chr` rule language.

Two extensions remain possible without breaking monotonicity:

- **Ask (from concurrent constraint programming):** a node `ask c x` that the search releases once `c` has been derived into the log by a checked step. If it is never released, the answer is conditional on `c`, reported with a fourth flag, "floundered". CHR doesn't need it, so it isn't in the first version. `entails?` stays advisory: nothing soundness depends on uses it.
- **Hints at the strategy level:** which alternative of a choice, or which variable, to try first. Both alternatives stay in the tree, so the answer set can't change.

## Design debates and decisions

Three decisions shape everything else: pull-tabbing over monadic branching (D1), narrowing fuel over partial definitions (D3), and solver steps that are checked before they are applied (D13).

| Id | Decision | Rejected alternatives, and why | Serves |
| --- | --- | --- | --- |
| D1 | KiCS2 pull-tabbing with choice IDs | **Monadic branching** (a search monad with `do`-notation): forces monadic style and branches at every bind, even for values never inspected, so `(fun _ => 1) coin` gives the answer 1 twice. Pull-tabbing keeps direct style and branches only on inspection. | L2, L5, L6 |
| D2 | A generated lifted type per inductive type, with an n-ary `choice` carrying constructor arities, `fail`, `hole`, `guard` and `cut` added | **One generic wrapper `ND α` around plain `α`:** can't place a hole inside a structure, such as `cons 1 (hole i)`, which narrowing needs. (`ND α` is used only inside the tier 2 combinator.) **A binary choice with a per-type arity table:** the choice lives at the result type of the narrowing function, so the table can't supply the arity; and types with one or many constructors would need special cases. | L6 |
| D3 | Narrowing fuel as the outer structural recursion, passing the current fuel level; a fuel-indexed matcher with closure branches per inner match; a nested pattern becomes a mutual auxiliary only when all recursion below it stays on its own sub-fields, with recursion on a sibling passed in suspended | **`partial` / `partial_fixpoint`:** admit unbounded recursion. **Restart on each hole:** total, but repeats all prior work per expansion; kept as the fallback. | L3, L9 |
| D4 | Strict evaluation; a `choice` node's alternatives are a function `Nat → T`, which is the suspension | **Laziness throughout (`Thunk` in every field):** heavy, and reference counting leaks on cyclic structures. **`Thunk` children:** measured 2.4–2.9× slower with up to 6× the peak memory, and recursion through `.get` isn't structural. | L3, L10 |
| D5 | Everything happens in the elaborator and `MetaM`; output is ordinary declarations | **A pass in Lean's code generator:** the compiled code would differ from what the kernel checked. | L9 |
| D6 | A logic definition is written `@[logic] def` and intercepted by an elaborator for Lean's own declaration syntax, before the stock one. It is elaborated at plain types against site-tagged opaque placeholders into a skeleton under a reserved namespace, with names resolved through temporary plain-typed stubs; only the lifted form is public. No proof from a skeleton is trusted: lifting erases proofs and re-establishes each obligation by a run-time decision, or rejects the definition. | **A reserved `logic` keyword:** breaks identifiers named `logic` in importing files (L1). **An ordinary attribute handler:** runs only after a public plain-typed declaration exists. **Elaborating at lifted types:** every literal, instance and `match` breaks (tested). **A public plain-typed version:** theorems about it would disagree with execution. **Transparent placeholders:** `decide` then proves facts the lifted program doesn't satisfy (tested). **Private skeletons:** can't be referenced across modules. **A hand-written name resolver:** duplicates Lean's own rules and their priorities. | L1, L4, L11 |
| D7 | The choice operator reaches `Logic.choice` through a scoped macro rule, active only inside logic definitions, which also inserts a site number | **A scoped elaborator:** never consulted, because the core macro expands first (tested). **A global instance on lifted types:** never consulted when bodies elaborate at plain types, and adds instance search to every use of the operator. **A new operator such as Curry's `?`:** clashes with Lean's `?` in names and metavariables. | L1, L2 |
| D8 | Tier 1 lifting reads the structural pre-definition (the body before recursor compilation, with its matchers and structural argument), reached through one small interface, with the unfolding equation as a tested fallback | **Equation lemmas:** overlapping patterns carry negative side conditions, and inner matches still appear as matcher applications. **Kernel recursors (`brecOn`):** obscure the rules. **The compiler's intermediate form:** absent for noncomputable skeletons, types erased, already optimised (tested). | L8 |
| D9 | Numbers are a native value when known and a theory term when not. A match on `n + 1` over an unknown becomes a split between `e = 0` and `e ≥ 1`. Binary (ℕ, ℤ) and Stern–Brocot (ℚ) narrowing are only labeling strategies. | **A binary representation:** Lean's functions on `Nat` match `n + 1`, which isn't a subterm in binary, so none would lift structurally. **Unary narrowing:** exponentially slow. **Narrowing alone:** can't refute or describe infinite answer sets, and is impossible over ℝ. | L8, L10, L12 |
| D10 | `=:=` binds and never expands holes, so it takes no fuel; unifiers pass continuations and bind parents before arguments. Bindings are kept at canonical IDs; aliasing two decided variables merges them using the arity recorded in each decision; an occurs check guards the aliasing of undecided variables; maps stay well-scoped. Specified against coherent valuations (Meaning); the merge case is proved (step 2d), and so is the operand-level meaning of `=:=` for `N.L` and `Bool.L` (`KicsLean/Equality.lean`). Lean's `==` is lifted from `BEq`. | **Only `==`:** forces enumeration where binding would do. **Treating two decided variables as a disagreement:** the first prototype then reported no answers, flagged exhaustive, for the satisfiable query `x =:= 1; y =:= 1; x =:= y` (tested, now fixed). **Specifying over every map the binding operation can build:** such maps can hold orphaned or contradictory entries (tested), and the specification is then false. | L2, L4, L6 |
| D11 | Three ID kinds: program and solver IDs are paths, argument holes are `arg t i`; each logic variable owns its argument holes; paths are shared cons-lists with a cached hash. A determinism analysis omits the supply wherever no choice or variable can arise; a function parameter counts as able to create one. A change of map representation must preserve the valuations a map represents. | **Path numbers:** cost linear time per split and lookup at depth. **IDs without reserved subtrees:** collide with a variable's sub-IDs (an answer was lost in a prototype). **A lazy supply tree:** needs laziness. **A counter:** impure. | L3, L5, L10 |
| D12 | Search results carry three independent flags: narrowing cut, budget cut, undecided. A round is exhaustive when all three are false; then, for a program that refines with fuel, every value under any coherent valuation at any larger fuel is an instance of a reported answer (search side proved). Stopping early is allowed only for such programs. | **One three-valued flag:** a round can be both cut and undecided. **Answers only:** "no answer" would be ambiguous. | L4 |
| D13 | Theories propose steps (derive, split, close, fresh variables referred to by index with a sort, removed atoms) and the search applies each only after the theory's checker accepts it. The search owns the per-branch state and the active atoms; solvers see a read-only `BranchView`. Atoms are first-order and stay in `Type`; theories register by tag. | **Solvers writing branch state directly:** soundness would then need verified solvers. **Constraints packaged with their theory:** forces every lifted type into `Type 1`. **Lifted types parametrised by one constraint type:** closes the set of theories per program. | L4, L9, L12 |
| D14 | Search soundness is one theorem over `checkStep` and `checkModel`; each theory proves both checkers sound once. The whole propagation loop draws on one per-branch budget. | **Verified solvers:** far more proof work. **Trusted solvers:** break L9. **Per-call fuel only:** doesn't bound the propagation loop. | L3, L4, L9 |
| D15 | Initial theories: linear rational arithmetic (Farkas certificates) and quantifier-free linear integer arithmetic (cutting-plane certificates; `unknown` when fuel runs out) | **Branch-and-bound with Farkas leaves:** never terminates on `2x − 2y = 1`. **Polynomial real arithmetic now:** expensive, with hard certificates; can be added later as one more theory. | L12 |
| D16 | Nonlinear terms are narrowed one factor at a time until linear, under a fair labeling order. ℕ subtraction and division by a literal use fresh variables and guards in the lifted primitives. | **Rejecting nonlinear terms:** loses programs whose nonlinearity disappears once a variable is known. | L4, L12 |
| D17 | CHR theories: untrusted `findMatch`, trusted `applyChecked`, one lemma per rule; rule applications are replayed against the search's active atoms, never the solver's store | **Native solvers only:** every domain needs a hand-written solver. **Checking heads against the solver's store:** the store is untrusted, so the invariant wouldn't be provable. **Trusting compiled CHR:** needs a proof per compiled rule; with replayed certificates, a compiled engine needs no new proofs. | L9, L12 |
| D18 | Solvers are plain compiled Lean working on the explicit representation; logic mode gets no meta-logical primitives | **CHR compiled to logic mode with `var`/`nonvar` primitives:** `var` breaks monotonicity in the decision map, on which strategies and fuel depend; and the store would still have to be threaded explicitly. | L4, L9 |
| D19 | Guards only steer: soundness comes from each rule's lemma, which uses the guard's logical part alone. Rules that need `var` for soundness are written as disjunctions. | **Admitting rules by classifying their guards:** unnecessary once every step is checked. | L4, L12 |
| D20 | Tier 2: other computable functions are called unchanged on arguments made known first, with proof arguments from `Decidable` instances; tier 2 is strict in every argument. A function's tier is part of its meaning: logic definitions are tier 1; existing definitions are tier 2 unless declared tier 1 with the attribute `logic_narrowing` (`logic_rigid` declares tier 2 explicitly); the library declares tier 1 for the core list functions. A tier changes silently only with a proof that both lifts agree. Tier 3 is rejected with a message. | **Tier 1 for everything:** well-founded recursion and proof-carrying code would block most of the library. **Choosing the tier automatically by recursion form:** a library refactoring would change a logic program's answers. | L3, L8 |
| D21 | Proof-carrying types lift to their carriers: `Fin n` to an integer with bounds atoms; subtypes and structures with Prop fields to their data fields, with one guard per Prop field at every construction and at `free`; `Decidable p` to the lifted `Bool`. Proofs are erased. | **Lifting proofs:** a proof about an undetermined value can't exist. **Dropping Prop fields:** a `free` structure could then violate its invariant. | L8, L11 |
| D22 | Each lifted function gets generated lemmas: fuel monotonicity in argument-monotone form, a goodness proof (scoped terms, well-scoped guard bindings), and, with a plain original, adequacy on arguments known under any decision map. Adequacy is proved in the prototype for `add` and `not`; for structural recursion with narrowing, the fuel needed is the argument's value plus one. | **Search soundness alone:** says nothing about whether the transformation is right. **Monotonicity in fuel only:** doesn't compose across calls and can't justify exhaustiveness. **Adequacy on plain inputs only:** a defective lift can satisfy it. **A full reference semantics now:** research-size (Q12). | L4 |
| D23 | Each answer is reported once, in the first round that reaches it; answers are resolved through the decision map; a `cut` inside an answer counts. Search stops at the first round with no narrowing cut and nothing undecided, given a constant node budget per round, and only for a program that comes with its refinement proof. For binding-only programs later rounds repeat that round exactly (proved); with theories the stop is justified by coverage, not repetition. Once-only reporting is guaranteed while constraints are bindings; with theory atoms, answers from different rounds may overlap, and the result means the union of the regions they denote. | **Reporting every round's answers:** repeats every answer in each later round. | L4 |
| D24 | Encapsulated search follows Curry's set functions: a capsule has its own sub-supply, outer choices are pulled out, and a capsule returns a collection (a bag, in tree order) only if its inner search was exhaustive. It may depend on outer values only through ground data, outer choices and outer variables narrowed outside. Constraints on outer variables alone are split by negation where the theory has one; a constraint or binding linking inner and outer variables leaves the capsule undecided until the theory offers projection (Q8). | **Partial collections:** an `isEmpty` could be true at one fuel level and false at the next, breaking fuel monotonicity. **Negating a constraint that mentions inner variables:** the outer condition is a projection, not a negation. | L2, L4, L5 |
| D25 | Parallel search forks at choice nodes with `Task.spawn`, merges in tree order and splits the budget deterministically. A first-answer query with cancellation is a separate `IO` API. | **A shared budget counter:** results would depend on scheduling. | L7 |
| D26 | `free` at an indexed type requires a derivable `NonDet`: index types are data, constructor result indices are patterns over fields, and undetermined index-typed fields are enumerated under fuel. Matcher reconstruction for indexed types is untested. | **Narrowing arbitrary indexed families:** needs index analysis that is unsolved in general. Other indexed types still get choice, failure and matching. | L11 |
| D27 | Lifted functions take the supply at each application, one supply per group of lambdas. Lifting preserves sharing: source redexes are never beta-reduced, and the arguments of a partial application are bound before its closure is built. A function value fixes its fuel level where it is created; a choice between functions takes its ID when built and is eta-expanded; captured values keep their IDs; search results of function type are not allowed. A function received as an opaque value from plain Lean can only be used rigidly. | **Closures capturing a supply:** reuse IDs across calls and lose answers. **Beta-reducing source redexes, or eta-expanding partial applications:** duplicates a choice, so `(fun x => add x x) coin` gives 1 (tested on the step 3 lifter). | L4, L5 |

## Architecture

Unlike the GHC design, nothing in Lean needs forking, preprocessing or an added compiler pass: the whole extension is an ordinary Lean library.

*Diagram: The extension is library code: macros, a lifting pass and a search library (where each part lives · 6 stages, 3 added)*

Lean's parser, elaborator, kernel and compiler run unchanged; the kernel checks everything the lifting pass produces.

## Open questions

The prototype settled Q2 and Q6 by measurement. Step 2c and the step 3 experiments settled Q4, Q5, Q11 and Q14. Q12 is the largest open question; Q9 is a measurement for later steps.

| Id | Question | Candidate answer | Serves |
| --- | --- | --- | --- |
| Q1 | `free` at indexed types whose result indices are not patterns, such as `T (n + m)` | For linear ℕ indices, fresh variables with a guard. Rejected for now. | L11 |
| Q2 | Fuel bounds call chains, not search paths. How costly is iterative deepening in practice? | **Measured.** Round size grows polynomially in fuel, with degree the number of independent call chains, and iterative deepening costs about 2×. Revisit if real programs have many independent chains. | L10 |
| Q3 | Is `free` a term (`let x : α := free`) or a binder (`fresh x : α`)? | A term, with the supply inserted by lifting. To be checked against how it reads in `do` blocks. | L2 |
| Q4 | Source for tier 1 lifting: the matchers' case trees, or the compiler's proof-erased intermediate form, while still emitting kernel-checked declarations? | **Settled:** the structural pre-definition and its matchers' case trees (D8). The compiler's intermediate form doesn't work for noncomputable skeletons. | L8, L9 |
| Q5 | Lifted types nested through containers need `SizeOf` generation turned off. Does anything else rely on it? | **Settled:** nothing needs turning off with the n-ary node (tested on nested types). | L8 |
| Q6 | `Unit → T` or `Thunk T` for suspended children? | **Settled: `Unit → T`** (D4). | L10 |
| Q7 | Mixing theories: casts such as `(n : ℚ)`, and variables shared between theories | Mixed linear integer–rational arithmetic is decidable, so a combined theory could later replace the two initial ones. Nelson–Oppen-style exchange only if needed. | L12 |
| Q8 | Projecting constraints onto chosen variables, which is quantifier elimination: needed to present answers, and for capsules whose constraints link inner and outer variables (D24) | Fourier–Motzkin for ℚ and Omega-style elimination for ℤ. Worst case exponential, so optional, and shown beside the raw log unless certified equivalent. | L4 |
| Q9 | When does the search call `check`: at every guard, or when a branch finishes? | At every guard, incrementally, to prune early. To be measured. | L10 |
| Q10 | How much existing CHR solver code has provable per-rule lemmas? | Survey the solvers distributed with SWI-Prolog's CHR library and those in Frühwirth's book. Watch for Prolog built-ins in bodies, `passive` pragmas and termination that depends on rule order. | L12 |
| Q11 | Which tier does a function get when no declaration is given? | **Settled:** logic definitions are tier 1; undeclared existing definitions are tier 2 (D20). | L1, L8 |
| Q12 | A reference semantics for the first-order core (call-time choice over partial values), and a proof that lifting agrees with it | Research-size. Until then, behaviour on partial arguments is defined by the lift and its tier (D22). | L4 |
| Q13 | Skeleton names across namespaces, imports, partial application and mutual recursion | **Mostly settled:** the reserved namespace and environment extension work across namespaces, imports, mutual groups and partial application. Clashes with root or same-namespace plain names are to be resolved by temporary stubs (D6), tested so far for single terms. | L1, L8 |
| Q14 | Terms that refer to argument holes a constructor doesn't have: excluded by a hypothesis on terms, or made harmless by changing how aliases reach descendants? | **Settled:** a hypothesis on terms plus well-scoped maps; lifted code satisfies it by construction (proved for the prototype types). | L4 |
| Q15 | Types with no nullary constructor, or no ground inhabitant at all (such as an inductive whose only constructor takes itself): how are instances of open answers built? | A per-type default ground term, derived like Inhabited; free is rejected at a type without one. Inhabitation of the type is distinguished from inhabitation of each constructor's fields: `free` is accepted only when every type reachable through fields has a finite ground value, no reachable type is a function type, and the type is closed (no type variable). This is conservative: `List Empty` and a polymorphic `free : List α` are rejected, not narrowed with pruned branches (REVIEW-3Y-2D-T2 §3; tests A1–A4). | L4 |
| Q16 | Does Lean's elaborator ever beta-reduce or inline a let in a skeleton before the lifter sees it? | Not observed. Check on the sharing regressions at the earliest representation the lifter reads. | L5 |

## Prototype plan

The first milestone proves the semantics before any automation: hand-lift a small example, then prove search sound and run the regression tests.

1. **Hand-lifted core, no metaprogramming.** Done (`doc/reports/REPORT.md`).
2. **Denotation and search.** Done, corrected in step 2b (`doc/reports/REPORT-2.md`) and rebuilt on valuations in step 2c (`doc/reports/REPORT-2c.md`): `sem`, well-scoped maps, the unification specification, per-round completeness and the exhaustiveness theorem for good programs. **Step 2d** is done (`doc/reports/REPORT-2d.md`): the merge case, unifiers emit well-scoped bindings and preserve goodness, the result for the accumulated list, and `Refining.search`, which requires a refining program. Since then, `=:=` is proved to decide equality of its operands for `N.L` and `Bool.L` (`KicsLean/Equality.lean`).
3. **Elaboration and generation.** Experiments done (`doc/reports/REPORT-3x.md`): placeholders, skeleton names, lifted types including nested and mutual ones, case-tree lifting of 15 functions and 11 core definitions, tier records. They found two sharing defects, name clashes and the flattening condition. **Step 3y** is done (`doc/reports/REPORT-3y.md`): the `@[logic]` surface, tier attributes and `deriving Lifted`; a lifter that passes the sharing regressions; the suspended-sibling case; name resolution through stubs. Follow-ups keep application boundaries in point-free aliases and reject `free` at types whose narrowing branches lack ground instances. Next, **step 3i**: the generator pointed at the real runtime, with generated monotonicity and goodness proofs, first for one end-to-end query (doc/REVIEW-19-22.md, section 7).
4. **Existing definitions.** Tier attributes; the tier 2 rigid lift (**step T2**, done: `doc/reports/REPORT-T2.md`; not yet called by generated code); tier 1 lifting on demand and proof-carrying types; native numbers (D9) before any wider library lifting.
5. **Theories.** `Branch`, `BranchView`, `Step`, both checkers and the search-soundness theorem; linear rational arithmetic with its Farkas checker; then integer arithmetic with its cutting-plane checker. Each theory is added only through `Theory`, which tests L12.
6. **CHR.** The `findMatch` / `applyChecked` engine over the search's active atoms; a small classic solver such as `leq` with its per-rule lemmas; then a port of an existing solver that uses `var/1` (Q10).
7. **Encapsulated and parallel search** (D24, D25).

**Order from here:** steps 2d, 3y and T2 are done. Step 3i is next; native numbers (D9) follow 3i. Theories, CHR, encapsulated and parallel search, a hash-map decision map and a zipper search wait until 3i and D9 are done.
