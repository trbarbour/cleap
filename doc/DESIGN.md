# Logic programming for Lean 4 via the KiCS2 transformation

Dec 12, 2026 · @Timothy Barbour

## Objective

Goal: a language that relates to Lean 4 as Curry relates to Haskell. That is Curry − Haskell + Lean: Lean's syntax and semantics unchanged, plus the minimum needed for functional logic programming, implemented with the KiCS2 transformation.

The extension is to be *definitional*: every new construct means a Lean term that the transformation produces, and Lean's kernel checks those terms. The meaning of a logic program is therefore stated in Lean and can be reasoned about in Lean.

Curry syntax is not a goal. Neither is anything Curry inherits from Haskell that Lean deliberately avoids, in particular unbounded recursion and laziness as part of the semantics.

The working assumption, from the objective: logic programming differs from functional programming mainly operationally (direction of data flow, search), so adding it need not change what a program declaratively computes. The section on meaning tests this and finds it true, with three refinements.

The design was reviewed on 2026-12-13 by a separate agent that had not seen how it was produced. Its claims about Lean were tested on Lean 4.25.0, and its corrections are reflected throughout.

## Requirements

Twelve requirements; every decision later in the doc names the ones it serves.

| Id | Requirement | Source |
| --- | --- | --- |
| L1 | **Conservative.** Every existing Lean program keeps its syntax, typing, meaning and performance. Logic features are opt-in. | Objective |
| L2 | **Minimal.** Add only choice, failure, logic variables, unification and encapsulated search. Reuse Lean's existing syntax and classes wherever they fit. | Objective |
| L3 | **Totality kept.** The transformation introduces no `partial`, `unsafe` or `partial_fixpoint` definitions. The only unbounded process is search, which is explicit and given a budget. | Objective: no unbounded recursion |
| L4 | **Declarative meaning in Lean.** Each logic computation denotes a set of answers, defined in Lean. Each lifted function provably agrees with its original on known inputs. Search is sound with respect to the denotation and complete in the limit, except for answers labelled undecided. | Objective |
| L5 | **Call-time choice.** A shared variable takes one value in each answer. | Curry |
| L6 | **Demand-driven branching.** A choice nobody inspects never branches, and a logic variable is expanded only when inspected (narrowing). | KiCS2 |
| L7 | **Search independent of evaluation.** Depth-first, breadth-first, iterative deepening and parallel search over the same evaluation. | KiCS2 |
| L8 | **Reuse of Lean definitions.** Existing computable Lean functions can be used in logic mode: structurally recursive ones with narrowing, others with their arguments grounded first. | Objective: conservative extension of Lean, not a separate language |
| L9 | **Kernel-checked.** The transformation's output is ordinary Lean declarations, with no `implemented_by` or `unsafe`. | Objective: definitional extension |
| L10 | **Cost.** Deterministic code runs at close to plain Lean speed. | KiCS2's determinism analysis |
| L11 | **Types and proofs stay deterministic.** Nondeterminism lives only in computationally relevant data. | Lean's logic |
| L12 | **Extensible constraint domains.** Primitive domains with equational theories are handled by constraint theories. A new domain is added as one more theory, without changing the transformation, the search or the existing theories. Initially: linear arithmetic over ℚ (which also covers linear constraints over ℝ) and quantifier-free linear integer arithmetic over ℕ and ℤ. | Primitives with equational theories (D9) |

## Meaning

A logic computation of type `α` cannot be a Lean term of type `α`. It denotes a set of answers in `α`, and Lean can define that set.

### Why not a plain term

Suppose `coin : Nat` were an ordinary term standing for 0 or 1, with `double x := x + x`. Lean proves `double coin = coin + coin` by unfolding. Under call-time choice they differ: `double coin` chooses once and gives {0, 2}, while `coin + coin` chooses twice and gives {0, 1, 2}.

An opaque `coin` would not make Lean inconsistent. The failure is that theorems Lean proves about `coin` would disagree with what execution produces, and `native_decide` could turn that disagreement into a proof of `False`.

So logic computations live in lifted types, written `L α` here. Inside them, referential transparency holds because each choice carries an ID from an explicit supply. `double (coin s)` and `let x := coin s; x + x` share one ID and agree. Two separate occurrences of `coin` draw different IDs, `coin s₁` and `coin s₂`, and are visibly different terms.

### The denotation

A decision map `D` assigns a branch to each choice ID, a constructor to each logic-variable ID, and a value to each theory variable. Evaluating `t : L α` at fuel `n` under `D` is an ordinary, total Lean function giving a value, a failure, a cut, or a report that it needs an undecided ID. Then:

```latex
\mathrm{answers}(t) = \{\, v \mid \exists n\, D.\ \mathrm{eval}_n(t, D) = \mathrm{value}(v) \,\}
```

Taking the union over fuel is sound only if more fuel never removes a value. Each lifted function therefore comes with a generated fuel-monotonicity lemma.

`answers` is defined on the transformation's output, so search soundness alone says nothing about whether the transformation is right. Each lifted function that has a plain original (an existing definition, or a `logic def` without choice, failure or free variables) also gets a generated adequacy theorem: on known inputs it agrees with its original, `f.L n s (embed x) = embed (f x)` for every fuel `n` and supply `s`. For the remaining `logic def`s, the lifted declaration is the meaning.

With constraint domains (L12), one answer is a substitution plus the constraints left over, such as `x > 2` over ℚ. It stands for a possibly infinite subset of `answers(t)`. An answer whose constraints were never decided may denote the empty set, and is labelled as undecided.

`answers` is defined for data types only. Search results of function type are not allowed (D27).

### Testing the working assumption

The assumption holds: direction of data flow and search order don't change `answers(t)`. Three refinements:

1. **Call-time versus run-time choice is semantic, not operational.** It changes the answer set: `double coin` gives {0, 2} under call-time choice and {0, 1, 2} under run-time choice. This design fixes call-time choice (L5).
2. **Search order changes cost and the order of answers, not which are found.** Each fuel round produces a finite tree, since it is a well-founded inductive value with finite branching. So every strategy finishes each round, and all strategies are complete in the limit over rounds. A node budget is still needed for feasibility.
3. **"No answer" is only knowable for finite search spaces.** The result says which case applies: exhaustive, cut by the budget, or left undecided by a solver (D12). Negation as failure is sound only in the exhaustive case.

### Strict evaluation doesn't change the meaning

Failure is a value (a `fail` node), not an exception. So a failure nobody inspects doesn't propagate: `(fun _ => 1) failed` gives 1 in Lean, as in lazy Curry. Because every evaluation step terminates (L3), there is no non-terminating argument for strictness to expose. Answer sets therefore agree with Curry's lazy semantics on the first-order total fragment.

Strictness affects cost. Suspended `choice` children are not memoised by default, so a child forced by several consumers is recomputed each time, a sharing loss KiCS2 doesn't have (D4, Q6).

## Strictness and termination

Laziness is not needed. Each job KiCS2 gave to Haskell's laziness has a strict, total replacement, and narrowing fuel keeps every lifted function structurally recursive. These claims were tested on Lean 4.25.0.

| What KiCS2 used laziness for | Replacement in Lean |
| --- | --- |
| Branching only on demand | Unchanged: a `choice` node is a value, and it branches only when a `match` inspects it (pull-tabbing works the same under strict evaluation). |
| Not computing both alternatives up front | `choice` children are suspended: `choice id (l r : Susp T)`, with `Susp T` = `Unit → T` by default (D4). |
| Infinite generators standing for logic variables | A `hole id` constructor, expanded one constructor level at a time when inspected. |
| Infinite search spaces | Rounds of increasing fuel; a `cut` node marks where a round ran out. |
| Infinite user-written generators such as `nats = 0 ? map succ nats` | Excluded. Lean rejects them as non-terminating; that is L3 working as intended. |

### The one obstacle: expanding a hole is corecursion

Pull-tabbing a choice is structural recursion. Recursing into `l ()` from `choice i l r` is accepted, because Lean treats applications of function-typed fields as structurally smaller. This was confirmed for plain, mutual, nested and indexed types.

Expanding a hole is not. In `isEven (hole i)`, the hole becomes `zero` or `succ (hole i')`, and the function then recurses on `succ (hole i')`, which is not smaller than `hole i`. Lifted functions that narrow are corecursive, so Lean rightly rejects them. Three ways out:

1. **`partial` or `partial_fixpoint`.** Rejected by L3. `partial_fixpoint` is kernel-checked, but it models possible non-termination as `none` for `Option`-like results, which is the unbounded recursion the objective excludes. It also can't help: an inductive result can't hold the infinite tree narrowing produces.
2. **Restart.** A lifted function returns `need i` on reaching a hole, and the search driver instantiates the hole and reruns the query from the top. Total and simple, but each expansion repeats all the work done before it.
3. **Narrowing fuel (chosen).** Fuel is the outer structural recursion. Each level is the original structural recursion, given the next level for the `hole` case and the current level of every lifted function it calls:

```lean
-- g: the original body, lifted. It recurses structurally on its own argument,
-- calls other lifted functions at the current level (h), and uses k on a hole.
def g (h : U.L → V.L) (k : T.L → R.L) : T.L → R.L := …

def f : Nat → T.L → R.L
  | 0,     x => g (h 0) (fun _ => .cut) x      -- budget spent: a hole yields `cut`
  | n + 1, x => g (h (n + 1)) (f n) x
```

Lean accepts this pattern as structural, axiom-free and reducible by `rfl`, including for recursive, mutually recursive and cross-calling functions. Two transformations are needed first:

- **Every `match` on something other than the function's structural argument gets its own fuel-indexed auxiliary matcher.** Pull-tabbing recurses on the scrutinee, so the recursion must be structural on it.
- **Nested patterns are flattened into single-level auxiliary functions** (`half (succ (succ n))` becomes `half (succ m) = half₂ m`). Otherwise the `succ (choice …)` case needs a recursive call on a non-subterm, and Lean silently falls back to well-founded recursion, whose results are irreducible.

Consequences of fuel:

- **Totality is structural**, given the two transformations, so definitions stay kernel-reducible (L3, L9).
- **Fuel bounds each call chain, not each search path.** In `f (h x)`, both `h` and `f` get a full budget. So round sizes can grow faster than geometrically, and the cost of iterative deepening is an open measurement (Q2).
- **Code outside logic mode never touches fuel.** Inside logic mode, every lifted `match` may meet a hole and needs `k`.
- **Each answer is reported once**, in the first round that finds it (D23). Answers are found again in every later round, so the search filters them by decision path; IDs are stable across rounds.
- **`cut` nodes report exhaustiveness.** A round that met no `cut` in any inspected position, including inside fully normalised answers, explored the whole space. A `cut` in a position nobody inspects is ignored.
- **The search driver takes an explicit budget.** Looping forever over increasing budgets is left to the user's own `partial def main`, an existing Lean feature the transformation doesn't use (L3).

## The transformation adapted to Lean

A `logic def` is written with plain Lean types and syntax, as in Curry, where every type is implicitly nondeterministic. It is elaborated at those plain types into a private skeleton, which the lifting pass turns into the public lifted declaration. No plain-typed public `coin : Nat` is ever declared (see Meaning).

```lean
logic def coin : Nat := 0 <|> 1
logic def double (x : Nat) : Nat := x + x

#eval search (fuel := 8) (double coin)    -- answers [0, 2], exhaustive
```

### Elaboration

- **Placeholders.** Inside a `logic def`, a scoped `HOrElse` instance makes `a <|> b` elaborate to `Logic.choice a (fun _ => b)`. `Logic.choice` is an ordinary definition returning its left argument. `Logic.failed` and `Logic.free` are `noncomputable opaque` constants requiring `[Nonempty α]`, since a `failed : α` for every `α` would inhabit `False`. Skeletons are therefore declared `noncomputable`; they are never executed.
- **Scoped, so conservative.** Outside `logic def`, `<|>` elaborates exactly as before (L1; tested). Inside, every `<|>` is logic choice, including on `Option` and other `Alternative` types.
- **The skeleton.** The elaborated definition is kept as a private auxiliary. Lean checks its termination like any definition, which identifies the structural argument the lifted version recurses on. The skeleton's placeholders give it a left-biased meaning that is never exposed.
- **Lifting replaces every placeholder** with the lifted construct, supplying IDs from the supply. `<|>` suspends only its right operand; lifting suspends both.

### Surface

- **Choice:** `a <|> b`.
- **Failure:** `failed`.
- **Logic variables:** `let x : α := free` (Q3).
- **Equality:** Lean's own `==`, lifted from the type's `BEq` instance, narrows by enumeration. `=:=` unifies without enumerating (D10).
- **Rule semantics:** Lean's `match` stays first-match (L1). Nondeterministic rule groups are written with `<|>` between alternatives.
- **Name resolution:** inside logic code, a name `f` refers to its lifted form `f.L`, lifted on demand (L8).

### Lifted types

Each inductive type gets a generated lifted type: the original constructors with lifted fields, plus five more.

```lean
inductive List.L (α : Type) where
  | nil
  | cons (head : α) (tail : List.L α)          -- α is itself a lifted type
  | choice (i : ID) (l r : Susp (List.L α))     -- suspended alternatives (D4)
  | fail
  | hole (i : ID)                              -- logic variable; owns the IDs below i
  | guard (g : ID) (c : Constraint) (x : List.L α)   -- constraint, asserted once per path
  | cut                                        -- fuel ran out here
```

`Constraint := bind (bs : List (ID × Decision)) | atom (a : Atom)`, where `Decision := ctor (index : Nat) | alias (j : ID)`. `=:=` on inductive types produces `bind`; theories produce `atom`. The search rejects a `bind` that disagrees with a decision already made for the same ID, and otherwise adds it to the decision map.

A class `NonDet α` provides `choice`, `fail`, `hole`, `guard` and `cut` at polymorphic types, as KiCS2's class of the same name does. Indices of indexed families stay unlifted (D26). Primitive numbers have their own representation (D9, Constraint domains).

The stock `inductive` command fails to generate `SizeOf` instances for lifted types nested through containers, such as `Tree.L` with a `List.L Tree.L` field. The kernel accepts the types, so the generator turns that instance off (Q5).

### Lifted functions

Each `match` gains alternatives for the new constructors:

```lean
def not.L (k : Bool.L → Bool.L) : Bool.L → Bool.L    -- k = next fuel level
  | .false        => .true
  | .true         => .false
  | .choice i l r => .choice i (fun _ => not.L k (l ())) (fun _ => not.L k (r ()))
  | .fail         => .fail
  | .cut          => .cut
  | .hole i       => narrow i k                      -- expand one level, continue with k
  | .guard g c x  => .guard g c (not.L k x)
```

A lifted function type takes the supply at application: `A → B` lifts to `Supply → A.L → B.L`, as with KiCS2's nondeterministic functions. A closure that captured a supply would reuse its IDs on every call, so `let f := fun _ => coin; f () + f ()` would give {0, 2} instead of {0, 1, 2}. A choice between functions is eta-expanded; that is exact for observation by application, which is all Lean allows (D27).

### Lifting existing definitions

Existing Lean definitions are lifted in three tiers (D8, D20, D21):

| Tier | Applies to | How | Cost |
| --- | --- | --- | --- |
| 1. Narrowing lift | Structural recursion over non-dependent data | Lifted from the definition's case tree, with nested patterns flattened | Full narrowing |
| 2. Rigid lift | Every other computable function, including well-founded recursion | A generic combinator grounds the arguments under fuel (enumerating holes, `cut` when spent) and calls the original unchanged. Proof arguments come from `Decidable` instances at run time; a false obligation is `fail`. | No demand-driven narrowing inside the function |
| 3. Rejected, with a message | Undecidable proof obligations, a logic value needed as a type index, type-valued or universe-polymorphic computation, `IO` and `ST` code | — | — |

Tier 2 was tested on `Nat.gcd` (well-founded) and on division with a `b > 0` precondition; both are accepted; the combinator adds no axioms (the gcd example shows only propext, inherited from Nat.gcd itself). It gives L8 for most of the library from the start, and makes lifting well-founded recursion a performance question rather than a blocker.

Proof-carrying types lift to their carriers, so lifted code never contains proofs:

- `Fin n` becomes an integer variable with atoms `0 ≤ x < n`; `n` must be known.
- `{x // p x}` becomes `x` with `guard (p.L x)`; Prop fields of structures are dropped.
- `Decidable p` becomes the lifted `Bool`, and `if h : c` becomes a match on it with `h` erased.
- Core instances on ℕ, ℤ and ℚ (`=`, `<`, `≤`) are a hand-written table producing theory atoms.

A function can move from tier 2 to tier 1 when worth it. For well-founded recursion, fuel then bounds recursion depth too, for those functions only.

Every lifted function gets a generated fuel-monotonicity lemma, and every one with a plain original also gets an adequacy theorem, `f.L n s (embed x) = embed (f x)` (see Meaning). For tier 2 the adequacy theorem is nearly immediate.

### Supply and IDs

- **Two namespaces:** `ID := prog (p : Path) | solver (n : Nat) (p : Path)`. Program choices and variables use the first; variables created by solvers use the second, numbered by a per-branch counter (D13).
- **A logic variable owns the whole ID subtree below its ID.** Its constructor choice and the IDs of its argument holes are numbered inside it. Otherwise they collide with supply IDs: in a prototype, `add (hole 1) (coin 3)` lost an answer when the coin's decision was read as the hole's constructor.
- **Paths are shared cons-lists with a cached hash.** Splitting a supply is O(1) and lookups are O(1) expected. Path numbers would grow with call depth, making each split and lookup cost linear in depth.
- **The same supply may serve both children of a pull-tabbed choice**, since the branches are exclusive.
- **Functions receive the supply only if the determinism analysis says they can create choices or variables** (L10).

### Search

`search (fuel := k) (strategy := .bfs) t` runs rounds at fuel 1, 2, 4, … up to `k`. Each branch carries a persistent `Branch` value: the decision map, with union-find aliasing for variable–variable bindings; the log of asserted atoms, keyed by guard ID; and per-theory solver caches. Answers are resolved through the decision map before they are reported: a `hole i` inside an answer may already be decided. Each answer is reported once (D23), together with the three-valued completeness flag (D12).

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
  | choice (i : ID) (l r : Susp Nat.L)
  | fail
  | guard (g : ID) (c : Constraint) (x : Nat.L)
  | cut
```

- **Matching keeps Lean's unary pattern structure.** A `match` on `0` / `n + 1` over an unknown `e` becomes a choice between `guard (e = 0)` with the zero branch and `guard (e ≥ 1)` with the successor branch applied to `lin (e − 1)`. The solver does the work that narrowing would do. Recursion on a known number runs in an auxiliary function that is structural on the native `Nat`; recursion on an unknown one goes through fuel, like a hole. Not yet tested.
- **Comparisons** on unknown values, such as `x ≤ 3`, become a choice between `guard (x ≤ 3)` with `true` and `guard (x > 3)` with `false`. So `if` works unchanged, and branches only when inspected (L6).
- **Every ℕ variable** gets the atom `x ≥ 0` when it is created.
- **Truncated subtraction `x − y` on ℕ:** a fresh `z`, and a choice between `guard (x = y + z)` and `guard (x < y ∧ z = 0)`.
- **`x / k` and `x % k` for a literal `k > 0`:** fresh `q` and `r` with `x = k·q + r ∧ 0 ≤ r < k`, without a split. `k = 0` follows Lean's conventions (`x / 0 = 0`, `x % 0 = x`). A non-literal divisor is nonlinear and is narrowed first.

Binary narrowing for ℕ and ℤ, and Stern–Brocot narrowing for ℚ, remain as labeling strategies for nonlinear terms, not as representations.

### The extension point: checked steps

Every effect a solver can have on a branch is one judgement: the asserted atoms Γ entail ∃ fresh ȳ. A₁ ∨ … ∨ Aₙ, where each Aᵢ is a list of atoms.

- **n = 0** closes the branch: a refutation.
- **n = 1** derives atoms. A deduced binding is a derived equality atom `x = t`.
- **n > 1** is a case split: a CHR∨ body, a disequality split, labeling.
- **`fresh > 0`** introduces existential variables.

```lean
structure Step where
  fresh : Nat                 -- number of new solver variables
  alts  : List (List Atom)    -- [] closes, [as] derives, more splits
  cert  : Term                -- theory-specific justification

structure Theory where
  tag       : Name
  State     : Type                                  -- untrusted cache
  init      : State
  propagate : (fuel : Nat) → Branch → State → Atom → State × List Step
  wake      : (fuel : Nat) → Branch → State → ID → Term → State × List Step
  check     : (fuel : Nat) → Branch → State → Verdict   -- sat with a model, a closing Step, or unknown
  entails?  : Branch → Atom → Option Bool              -- optional query
  checkStep : List Atom → Step → Bool                  -- trusted
  sound     : ∀ Γ s, checkStep Γ s = true → Entails Γ s
  denote     : Atom → Env → Prop
  checkModel : List Atom → Model → Bool                -- trusted
  modelSound : ∀ Γ m, checkModel Γ m = true → Satisfiable Γ
```

The search owns the `Branch`: decision map, atom log keyed by guard ID, solver-variable counter, and each theory's `State`. Solvers read it freely, including asking whether a variable is bound; they can't write to it. The search checks each proposed step against the atom log with the theory's `checkStep`, and only then applies it:

- **Derived equalities** go into the decision map, with union-find for variable–variable aliasing, including the variables' descendant IDs. Every other theory is then woken with the binding.
- **Splits** become `choice` nodes with solver-namespace IDs, so strategies and call-time choice apply unchanged.
- **Fresh variables** get solver-namespace IDs from the branch's counter. This is deterministic, because the order of assertions along a path is fixed by the tree. Each solver variable owns its ID subtree, so program code can narrow it if it escapes through a binding.

Search soundness is then one theorem over `checkStep`, for any solver. A sat verdict is accepted only after checkModel accepts its model, so a buggy solver can only make the search slower or less complete.

**Atoms are first-order.** `Term := var | int | rat | app (f) (args : List Term)` and `Atom := {theory, pred, args}` stay in `Type`, so lifted types do too. Each theory supplies a decoder to its own typed atoms, a denotation `Atom → Env → Prop`, and smart constructors, so user code never builds raw atoms. A malformed atom decodes to nothing and yields `unknown`. Theories register by unique tag in an environment extension (L12). `=:=` on inductive types doesn't go through atoms: it produces bind constraints on IDs, as in KiCS2.

**Guards carry IDs.** Pull-tabbing copies nodes, so in `x + x` with `x = guard g c v` both operands carry the guard. The search asserts each guard ID once per path. A multiset store, as in CHR, would otherwise count `c` twice.

**Fuel and presentation.** `propagate`, `wake` and `check` take fuel; running out leaves the atoms in the log and marks the answer undecided. An answer is shown as the raw substitution and atom log; a theory's simplified form is shown beside it unless the theory certifies the two equivalent (Q8).

### Initial theories

| Theory | Domain | Decides | Refutation certificate |
| --- | --- | --- | --- |
| Linear rational arithmetic | ℚ, and linear constraints over ℝ | Linear equalities, inequalities and disequalities (a disequality is a split into `<` or `>`) | Farkas certificate: a non-negative combination of the constraints yielding `0 < 0`; checked in linear time |
| Quantifier-free linear integer arithmetic | ℕ and ℤ | Linear constraints over integer variables, given enough fuel; otherwise `unknown` | A cutting-plane derivation ending in `0 ≤ −1`, from four rules (below) |

The integer theory's certificate rules, each with a few-line soundness proof:

1. A non-negative integer combination of earlier inequalities.
2. Division with rounding: from `Σ aᵢxᵢ ≤ b` with `g = gcd(aᵢ)`, derive `Σ (aᵢ/g) xᵢ ≤ ⌊b/g⌋`.
3. An equality whose coefficients' gcd doesn't divide its constant is false. This refutes `2x − 2y = 1` in one step, a case where branch-and-bound alone never terminates.
4. A branch `x ≤ c ∨ x ≥ c + 1`, with a sub-refutation for each side.

The checker is linear in the size of the certificate, and the format doesn't depend on the solver: simplex with branch-and-cut and Omega-style elimination can both produce it. Lean's own `omega` tactic is not a model for completeness: its source notes that it is not yet a full decision procedure.

### Outside the theories

- **Nonlinear terms** (`x * y` with both unknown): narrow one factor until the term is linear, with binary labeling over ℕ and ℤ and Stern–Brocot labeling over ℚ. Complete in the limit; a constraint with no solution, such as `x * x = 2` over ℚ, runs until the budget cuts it.
- **Mixing theories:** equality is the only shared language. Each variable belongs to one theory, fixed by its type, so exchanging equalities is enough for now. Casts such as `(n : ℚ)` for an integer `n` are not supported yet (Q7).

### CHR as a way to implement theories

A theory can be written as Constraint Handling Rules instead of as a native solver. The CHR engine is ordinary compiled Lean that proposes checked steps, so existing solvers port by translating their rules and proving one lemma per rule (D17).

| `Theory` field | CHR counterpart |
| --- | --- |
| `State` | The constraint store with constraint identifiers, the propagation history and indexes |
| `propagate`, `wake` | Apply rules to a fixpoint, with fuel (CHR programs need not terminate), emitting one step per rule application |
| `checkStep` | Replays one rule application from its certificate: rule index, matched constraint identifiers, substitution |
| `check` | A closing step when the store derives `false`; `sat` only for solvers whose solved forms are proved satisfiable; otherwise `unknown` |
| `Step` with `fresh > 0` | Existential variables in a rule body |
| `Step` with several alternatives | CHR∨ bodies and labeling |
| Derived equality atoms | Built-in tells (`X = t`) in rule bodies |

**One lemma per rule, proved once in Lean.** A simpagation rule `Hₖ \ Hᵣ <=> G | B` (kept heads `Hₖ`, removed heads `Hᵣ`) needs `Gₗ → (Hₖ ∧ Hᵣ ↔ ∃ȳ. Hₖ ∧ B)`, where `Gₗ` is the logical part of the guard and `ȳ` are the body's fresh variables. A propagation rule `Hₖ ==> G | B` needs only `Gₗ → (Hₖ → ∃ȳ. B)`. A guard like `nonvar(X)` has no formula reading, so the lemma quantifies over `X`'s constructors instead.

**The engine splits into an untrusted and a trusted part:**

- **`findMatch`, untrusted:** indexing, rule order, and steering by guards such as `var(X)`.
- **`applyChecked`, trusted:** confirms that the matched heads are in the store and the logical guard holds, then emits the body as a step.

One invariant is proved once for `applyChecked`, over any rule set with lemmas: the atom log is equivalent to ∃ȳ. store ∧ built-ins. It justifies both refutations (the store derives `false`) and presenting the store as the answer. A later compiled CHR needs no new proofs: it emits the same certificates, and the plain `applyChecked` replays them.

Soundness doesn't depend on confluence. Detecting unsatisfiability, the canonical form of answers and the exhaustiveness flag do.

### Meta-logical guards

The solver is plain Lean code that receives the decision map and the store as data, so `var(X)` is a pure function of the decision map. No impure primitive is needed anywhere.

With checked steps, a guard only chooses which steps get proposed. A step is accepted only if the rule's lemma, which uses the guard's logical part alone, justifies it. So any guard, including `var`, `nonvar` and `==`, may be used for steering, and soundness never depends on its operational value.

A rule that commits to a default *because* a variable is unbound, such as `var(X) | X = 0`, has no provable lemma, so it can't be registered. It is written as a disjunction instead (`X = 0 ; X ≠ 0`), which becomes a split.

Logic mode gets no meta-logical primitives (D18). Strategies, fuel monotonicity and deduplication across rounds all need evaluation to be monotone in the decision map: extending it never changes a value already produced. `var` violates that by definition. Users see constraints only as ordinary lifted predicates, which add guards (tell), plus the `chr` rule language.

Two extensions remain possible without breaking monotonicity:

- **Ask (from concurrent constraint programming):** a node `ask c x` that the search releases once `entails?` confirms `c`. If it is never released, the answer is conditional on `c`, reported with a fourth completeness value, "floundered". CHR doesn't need it, so it isn't in the first version.
- **Hints at the strategy level:** which alternative of a choice, or which variable, to try first. Both alternatives stay in the tree, so the answer set can't change.

## Design debates and decisions

Three decisions shape everything else: pull-tabbing over monadic branching (D1), narrowing fuel over partial definitions (D3), and solver steps that are checked before they are applied (D13).

| Id | Decision | Rejected alternatives, and why | Serves |
| --- | --- | --- | --- |
| D1 | KiCS2 pull-tabbing with choice IDs | **Monadic branching** (a search monad with `do`-notation): forces monadic style and branches at every bind, even for values never inspected, so `(fun _ => 1) coin` gives the answer 1 twice. Pull-tabbing keeps direct style and branches only on inspection. | L2, L5, L6 |
| D2 | A generated lifted type per inductive type, with `choice`, `fail`, `hole`, `guard` and `cut` added | **One generic wrapper `ND α` around plain `α`:** can't place a hole inside a structure, such as `cons 1 (hole i)`, which narrowing needs. (ND α is used only inside the tier 2 combinator.) | L6 |
| D3 | Narrowing fuel as the outer structural recursion, passing the current level of called functions; a fuel-indexed matcher per non-argument scrutinee; nested patterns flattened first | **`partial` / `partial_fixpoint`:** admit unbounded recursion. **Restart on each hole:** total, but repeats all prior work per expansion; kept as the fallback. | L3, L9 |
| D4 | Strict evaluation; `choice` children suspended through one abstraction `Susp`, `Unit → T` by default | **Laziness throughout (`Thunk` in every field):** heavy, and reference counting leaks on cyclic structures. **`Thunk` children:** memoise but keep forced subtrees alive; decided by benchmark (Q6). | L3, L10 |
| D5 | Everything happens in the elaborator and `MetaM`; output is ordinary declarations | **A pass in Lean's code generator:** the compiled code would differ from what the kernel checked. | L9 |
| D6 | A `logic def` is elaborated at plain types against scoped opaque placeholders into a private skeleton; only the lifted form is public | **Elaborating at lifted types:** every literal, instance and `match` breaks (tested). **A public plain-typed version:** theorems about it would disagree with execution. | L1, L4 |
| D7 | The choice operator `a <\|> b` reaches `Logic.choice` through a scoped `HOrElse` instance, active only inside `logic def` | **A global instance on lifted types:** never consulted when bodies elaborate at plain types, and adds instance search to every use of the operator. **A new operator such as Curry's `?`:** clashes with Lean's `?` in names and metavariables. | L1, L2 |
| D8 | Tier 1 lifting works from the definition's case tree (`casesOn` inside its matchers) | **Equation lemmas:** overlapping patterns carry negative side conditions, and inner matches still appear as matcher applications. **Kernel recursors (`brecOn`):** obscure the rules. | L8 |
| D9 | Numbers are a native value when known and a theory term when not. A match on `n + 1` over an unknown becomes a split between `e = 0` and `e ≥ 1`. Binary (ℕ, ℤ) and Stern–Brocot (ℚ) narrowing are only labeling strategies. | **A binary representation:** Lean's functions on `Nat` match `n + 1`, which isn't a subterm in binary, so none would lift structurally. **Unary narrowing:** exponentially slow. **Narrowing alone:** can't refute or describe infinite answer sets, and is impossible over ℝ. | L8, L10, L12 |
| D10 | `=:=` binds IDs on inductive types, with union-find aliasing that covers descendant IDs; on numbers it produces theory atoms. Lean's `==` is lifted from `BEq`. | **Only `==`:** forces enumeration where binding would do. | L2, L6 |
| D11 | Two ID namespaces (program, solver); each logic variable owns its ID subtree; paths are shared cons-lists with a cached hash; a determinism analysis omits the supply wherever no choice or variable can arise | **Path numbers:** cost linear time per split and lookup at depth. IDs without reserved subtrees collide with a variable's sub-IDs (an answer was lost in a prototype). **A lazy supply tree:** needs laziness. **A counter:** impure. | L3, L5, L10 |
| D12 | A three-valued completeness flag: exhaustive, cut by the budget, or undecided by a solver | **Answers only:** "no answer" would be ambiguous. **Two values:** can't express a solver's "unknown". | L4 |
| D13 | Theories propose steps (derive, split, close, fresh variables) and the search applies each only after the theory's checker accepts it. The search owns the per-branch state. Atoms are first-order and stay in `Type`; theories register by tag. | **Solvers writing branch state directly:** soundness would then need verified solvers. **Constraints packaged with their theory:** forces every lifted type into `Type 1`. **Lifted types parametrised by one constraint type:** closes the set of theories per program. | L4, L9, L12 |
| D14 | Search soundness is one theorem over `checkStep`; each theory proves its checker sound once | **Verified solvers:** far more proof work. **Trusted solvers:** break L9. | L4, L9 |
| D15 | Initial theories: linear rational arithmetic (Farkas certificates) and quantifier-free linear integer arithmetic (cutting-plane certificates; `unknown` when fuel runs out) | **Branch-and-bound with Farkas leaves:** never terminates on `2x − 2y = 1`. **Polynomial real arithmetic now:** expensive, with hard certificates; can be added later as one more theory. | L12 |
| D16 | Nonlinear terms are narrowed one factor at a time until linear. ℕ subtraction and division by a literal use fresh variables and guards in the lifted primitives. | **Rejecting nonlinear terms:** loses programs whose nonlinearity disappears once a variable is known. | L4, L12 |
| D17 | CHR theories: untrusted `findMatch`, trusted `applyChecked`, one lemma per rule; a rule application's certificate is replayed by the checker | **Native solvers only:** every domain needs a hand-written solver. **Trusting compiled CHR:** needs a proof per compiled rule; with replayed certificates, a compiled engine needs no new proofs. | L9, L12 |
| D18 | Solvers are plain compiled Lean working on the explicit representation; logic mode gets no meta-logical primitives | **CHR compiled to logic mode with `var`/`nonvar` primitives:** `var` breaks monotonicity in the decision map, on which strategies and fuel depend; and the store would still have to be threaded explicitly. | L4, L9 |
| D19 | Guards only steer: soundness comes from each rule's lemma, which uses the guard's logical part alone. Rules that need `var` for soundness are written as disjunctions. | **Admitting rules by classifying their guards:** unnecessary once every step is checked. | L4, L12 |
| D20 | Tier 2: other computable functions are called unchanged on arguments grounded under fuel, with proof arguments from `Decidable` instances. Tier 3 is rejected with a message. | **Tier 1 for everything:** well-founded recursion and proof-carrying code would block most of the library. | L3, L8 |
| D21 | Proof-carrying types lift to their carriers: `Fin n` to an integer with bounds atoms, subtypes to a guarded carrier, `Decidable p` to the lifted `Bool`, with proofs erased | **Lifting proofs:** a proof about an undetermined value can't exist. | L8, L11 |
| D22 | Each lifted function gets a generated adequacy theorem and a fuel-monotonicity lemma | **Search soundness alone:** says nothing about whether the transformation is right. | L4 |
| D23 | Each answer is reported once, in the first round that reaches it; answers are resolved through the decision map; a `cut` inside an answer counts | **Reporting every round's answers:** repeats every answer in each later round. | L4 |
| D24 | Encapsulated search follows Curry's set functions: a capsule has its own sub-supply, outer choices are pulled out, and a capsule returns a collection only if its inner search was exhaustive. Constraints on outer variables are split using the theory's negation, or left undecided. | **Partial collections:** an `isEmpty` could be true at one fuel level and false at the next, breaking fuel monotonicity. | L2, L4, L5 |
| D25 | Parallel search forks at choice nodes with `Task.spawn`, merges in tree order and splits the budget deterministically. A first-answer query with cancellation is a separate `IO` API. | **A shared budget counter:** results would depend on scheduling. | L7 |
| D26 | `free` at an indexed type requires a derivable `NonDet`: index types are data, constructor result indices are patterns over fields, and undetermined index-typed fields are enumerated under fuel | **Narrowing arbitrary indexed families:** needs index analysis that is unsolved in general. Other indexed types still get choice, failure and matching. | L11 |
| D27 | Lifted functions take the supply at each application; a choice between functions is eta-expanded; search results of function type are not allowed | **Closures capturing a supply:** reuse IDs across calls and lose answers. | L4, L5 |

## Architecture

Unlike the GHC design, nothing in Lean needs forking, preprocessing or an added compiler pass: the whole extension is an ordinary Lean library.

&#91;embedded content: where each part lives · 6 stages, 3 added\]

Lean's parser, elaborator, kernel and compiler run unchanged; the kernel checks everything the lifting pass produces.

## Open questions

Q2, Q6 and Q9 are measurements the prototype must make; the rest are design questions with candidate answers.

| Id | Question | Candidate answer | Serves |
| --- | --- | --- | --- |
| Q1 | `free` at indexed types whose result indices are not patterns, such as `T (n + m)` | For linear ℕ indices, fresh variables with a guard. Rejected for now. | L11 |
| Q2 | Fuel bounds call chains, not search paths, so round sizes may grow faster than geometrically. How costly is iterative deepening in practice? | Measure in the prototype. Alternatives: a node budget per round, or threading remaining fuel through results so it bounds paths. | L10 |
| Q3 | Is `free` a term (`let x : α := free`) or a binder (`fresh x : α`)? | A term, with the supply inserted by lifting. To be checked against how it reads in `do` blocks. | L2 |
| Q4 | Source for tier 1 lifting: the matchers' case trees, or the compiler's proof-erased intermediate form, while still emitting kernel-checked declarations? | The intermediate form has explicit case trees, direct recursion and no proofs. Untested. | L8, L9 |
| Q5 | Lifted types nested through containers need `SizeOf` generation turned off. Does anything else rely on it? | Flattening nested patterns (D3) removes the well-founded fallback that would need it. To be confirmed. | L8 |
| Q6 | `Unit → T` or `Thunk T` for suspended children? | Decide by benchmark. Both are equal in the logic, so no proof changes either way. | L10 |
| Q7 | Mixing theories: casts such as `(n : ℚ)`, and variables shared between theories | Mixed linear integer–rational arithmetic is decidable, so a combined theory could later replace the two initial ones. Nelson–Oppen-style exchange only if needed. | L12 |
| Q8 | Presenting answers: projecting constraints onto the query's variables is quantifier elimination | Fourier–Motzkin for ℚ and Omega-style elimination for ℤ. Worst case exponential, so optional, and shown beside the raw log unless certified equivalent. | L4 |
| Q9 | When does the search call `check`: at every guard, or when a branch finishes? | At every guard, incrementally, to prune early. To be measured. | L10 |
| Q10 | How much existing CHR solver code has provable per-rule lemmas? | Survey the solvers distributed with SWI-Prolog's CHR library and those in Frühwirth's book. Watch for Prolog built-ins in bodies, `passive` pragmas and termination that depends on rule order. | L12 |
| Q11 | Inside a capsule, constraints on outer variables for a theory without negation | Left undecided. Acceptable as a stated restriction? | L4, L12 |

## Prototype plan

The first milestone proves the semantics before any automation: hand-lift a small example, then prove search sound and run the regression tests.

1. **Hand-lifted core, no metaprogramming.** `Bool.L`, `List.L` and a Peano `N.L` with all five extra constructors, and `bind` constraints for `=:=`; `NonDet`; path IDs with variable-owned subtrees; lifted functions in fuel style, including one with a flattened nested pattern and one matching a non-argument. Confirm every definition is structural and axiom-free.
2. **Denotation and search.** `eval`, `answers` as a union over fuel, breadth-first search with once-only reporting and the three-valued flag. Prove search soundness and fuel monotonicity for the example. Tests, where a hole at fuel 0 expands once into `cut` children: `double coin` gives 0, 2, exhaustive; `coin + coin` gives 0, 1, 1, 2, exhaustive; `add (hole) (coin)` at fuel 3 gives 0, 1, 1, 2, 2, 3 with flag cut (the ID-collision regression); `let x := free; x + x =:= 4; x` gives no answer below fuel 3, the single answer 2 with flag cut at fuel 3–4, and 2 with flag exhaustive from fuel 5. Measure Q2 and Q6.
3. **Elaboration and generation.** Placeholders, skeletons and the scoped `<|>`; generated lifted types and `NonDet` instances; lifting `logic def`s from case trees with flattening; generated adequacy and monotonicity theorems.
4. **Existing definitions.** The tier 2 rigid lift first (`Nat.gcd`, division), then tier 1 lifting on demand and proof-carrying types.
5. **Theories.** `Branch`, `Step`, `checkStep` and the search-soundness theorem; linear rational arithmetic with its Farkas checker; then integer arithmetic with its cutting-plane checker; `det`/`lin` numbers. Each theory is added only through `Theory`, which tests L12.
6. **CHR.** The `findMatch` / `applyChecked` engine; a small classic solver such as `leq` with its per-rule lemmas; then a port of an existing solver that uses `var/1` (Q10).
7. **Encapsulated and parallel search** (D24, D25).
