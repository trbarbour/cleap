# Cleap design review — Logic programming in Lean 4

**13 December 2026** · [trbarbour/cleap](https://github.com/trbarbour/cleap) · Review of Timothy Barbour’s 12 December 2026 draft of **DESIGN.md**

**Recommendation — proceed with a first-order prototype.** Explicit choices, pure identifier supplies, structural recursion and bounded narrowing form a credible basis for functional logic programming in Lean. The largest risks concern which answers the transformation preserves and when search may claim to have found them all. Resolve those questions before generalising the elaborator or optimising the solver.

This review assesses the proposed language on its own terms. Exact compatibility with KiCS2 is unnecessary. References to decisions, requirements and line numbers refer to the supplied draft. Examples are schematic. I checked Lean language rules against the references below but did not independently run the draft’s Lean 4.25.0 experiments. The architecture illustration at line 400 was a placeholder in the supplied copy.

## 1. Findings at a glance

“Critical” identifies a risk to the advertised correctness guarantees. Several findings concern missing specifications or proof obligations. They do not imply a defect in Lean’s kernel.

| Priority | Finding | Decisions |
|---|---|---|
| Critical | Agreement on known inputs leaves logic behaviour unconstrained | D22 |
| Critical | Rigid and narrowing lifts can return different answers | D20 |
| Critical | Plain skeletons can justify proofs that cease to apply after lifting | D6, D21 |
| Critical | Unification needs acyclicity and reconciliation of existing bindings | D10, D11 |
| Critical | Solver checks need a fixed interpretation, freshness and explicit scope | D13, D14 |
| High | Value monotonicity alone cannot justify exhaustiveness | D3, D12, D22 |
| High | Auxiliary matchers must preserve structural recursion evidence | D3, D8 |
| High | Higher-order lifting must distinguish creation from application | D27 |
| High | Proof-carrying and indexed types require explicit support | D21, D26 |
| High | Duplicate suppression and search completeness need separate specifications | D23, D25 |
| High | Encapsulation can require existential projection | D24 |
| Medium | Strict evaluation can perform extensive unused work | D4 |
| Medium | Identifier and deterministic performance claims need benchmarks | D11, L10 |
| Medium | Solver state and theory registration need a concrete Lean representation | D13, L12 |

Keep the lifted inductive types, call-time choice IDs, separate search strategies, structural recursion with narrowing fuel, checked solver certificates and opt-in syntax.

## 2. What the adequacy theorem proves

*L4, D22 · lines 36–74*

The proposed answer set is a reasonable definition of observations of the generated term.

$$
\operatorname{answers}(t)=\{v\mid\exists n,D.\ \operatorname{eval}_n(t,D)=\operatorname{value}(v)\}.
$$

The proposed adequacy theorem says that for every fuel and supply, `f.L n s (embed x) = embed (f x)`. Consider this deliberately defective transformation.

```lean
def defectiveLift (f : Nat → Nat) : Nat.L → Nat.L
  | .det n => .det (f n)
  | _      => .fail
```

It satisfies deterministic adequacy and fuel monotonicity. It loses all answers involving choices, logic variables and guarded arguments. The same theorems can miss accidental sharing, duplicated choices, discarded alternatives and spurious constraints.

Defining a logic declaration by its translation is legitimate. If the project also wants to establish that translation implements the intended source behaviour, it needs an independent criterion. The kernel checks the propositions actually stated.

**Recommendation.** Define a small core language with a relation such as `Evaluates : Environment → Expression → Value → Prop`. Give rules for constructors, application, shared lets, choice, failure, fresh variables, matching and unification. Represent sharing explicitly in the environment. Include observations of partial data so that a consumer can ignore a failed tail.

For the supported fragment prove both directions of `v ∈ answers (lift e) ↔ Evaluates ρ e v`, with the environment supplied on both sides for open terms. Interpret symbolic answers as sets of valuations, and state solver qualifications separately. Keep the existing theorem as a useful deterministic corollary. A smaller first step is to prove the rules for hand-lifted combinators before attempting a general compiler proof.

## 3. Rigid lifting changes semantics

*L6, L8, D20 · lines 72–76 and 189–210*

```lean
def constantOne (_ : Nat) : Nat := 1

def first (xs : List Nat) : Nat :=
  match xs with
  | []     => 0
  | x :: _ => x
```

| Query | Demand-sensitive lift | Rigid lift grounding the whole argument |
|---|---|---|
| `constantOne failed` | 1 | No answer |
| `first (1 :: failed)` | 1 | No answer |
| `constantOne free` over Nat | One exhaustive result | Potentially unbounded enumeration |
| `first (1 :: free)` | One exhaustive result | Potentially unbounded enumeration |

Both lifts agree on every fully embedded input. Changing tiers can change the answer set, exhaustiveness and the result of an enclosing search. This directly affects the migration proposed at line 208.

Keep rigid adapters. Give each declaration a stable, inspectable lifting policy, for example `logic rigid Nat.gcd` and `logic derive List.head?`. Document the grounding boundary in L6. Permit transparent replacement only after proving observational equivalence for the supported calls.

## 4. Plain skeletons and dependent elaboration

*D6, D7, D21 · lines 124–149*

A left-biased definition of `Logic.choice` can be unfolded during definitional equality checking. Consider the following schematic example.

```lean
logic def example : Fin 1 :=
  ⟨(0 <|> 1), by decide⟩
```

If the skeleton reduces the choice to zero, its bound is provable. The lifted term can choose one. A correct `Fin` adapter must check the actual chosen value or reject the construction. The risk extends to indexing, casts, dependent applications, equality elimination, implicit proofs and termination arguments.

Kernel checking still protects Lean. A generated term can be well typed at a lifted carrier type while admitting data that violates the source invariant.

Making choice opaque removes one route to a false assumption. Two identical opaque applications can still be definitionally equal in a skeleton even when lifting assigns them independent IDs. Track dependencies on nondeterministic expressions. Initially allow those expressions only where types and proof obligations are independent of the chosen value, or where a registered rule reconstructs or checks the obligation.

Also specify resolution across declarations. In `logic def twice : Nat := coin + coin` the skeleton needs a plain-typed reference to `coin` while the public declaration is lifted. Maintain an explicit association between public names, private skeletons and lifts. Test namespaces, partial application, mutual recursion and imports. Protect the identity of each choice occurrence and each shared let through elaboration and simplification.

## 5. Structural recursion and narrowing fuel

*D3, D8, Q4 · lines 78–122*

The outer recursion on fuel and inner recursion on known structure are promising. A suspended recursive field `Unit → T.L` is strictly positive, and the recursor can supply induction hypotheses for its applications. The important test is whether the generated code preserves the structural relationship Lean needs.

```lean
def zip : List α → List β → List (α × β)
  | a :: as, b :: bs => (a, b) :: zip as bs
  | _, _             => []
```

Suppose the first list is structural. After revealing its head, a matcher for the second list may need to pull out a choice. It must retain the fields of the first list, the evidence that `as` is smaller, the appropriate recursion hypothesis, fuel and supply. Extracting an independent matcher that calls `zip` may hide the decrease. One approach passes the specialised recursive continuation for `as` to the second matcher.

Flattening nested patterns helps but does not establish a general translation. Existing definitions have already gone through matcher generation and recursion elaboration. A matcher exposes case distinctions, while the enclosing recursive structure may be encoded through recursors such as `brecOn`. A proof-erased compiler representation also risks losing information needed to reconstruct dependent terms.

Prototype new `logic def` declarations and imported definitions separately. For new declarations, retain intermediate information while elaborating. For imports, start with registered lifts and explicit rigid adapters. Test the recovery of case trees before committing to D8. See the Lean references on elaboration and recursive definitions below.

## 6. Exhaustiveness requires a stronger theorem

*D3, D12, D22 · lines 50–58, 105–122 and 427*

Value monotonicity says that an existing value survives an increase in fuel. Consider this counterexample.

```lean
def bad : Nat → Bool.L
  | 0     => .fail
  | _ + 1 => .true
```

It is value-monotone. At zero fuel the search finds no cut and no answer. Declaring exhaustive failure would be wrong.

Define refinement between approximations. A cut may become any computation. Genuine failure remains failure. A revealed constructor retains its tag as fields refine. Choices preserve identity and refine their alternatives. Guards preserve their meaning. With changing solver strategies, a semantic relation over sets of valuations may be more practical than syntactic tree refinement.

Prove that whenever a round is exhaustive, all larger budgets give the same semantic answer set. Include solver work, answer normalisation and search limits in the statement. This theorem should precede negation as failure and encapsulation.

Reconcile the fuel-zero conventions. Lines 105–107 cut immediately on a hole, while line 427 describes one expansion with cut children. Choose one convention before fixing exact regression counts.

## 7. Unification over finite inductive values

*D10, D11 · lines 166–168 and 212–222*

Constructor decisions and aliases can represent useful bindings. The following invariants are essential.

**Acyclicity.** Both `xs =:= 1 :: xs` and `n =:= N.succ n` have no solution among finite inductive values. A descendant alias back to its ancestor can create a cycle even if the union-find parent forest itself is acyclic. Check occurrence through aliases and constructor edges, or prove an equivalent invariant. Establish termination of dereferencing and normalisation.

**Reconciliation.** Binding `x` to `[1]` and `y` to `[2]` before aliasing them must fail. Their root constructors agree. Merging representatives must reconcile existing descendants as well as future lookups. Aliasing first must yield the same failure.

**Choice identity.** After `x =:= coin`, the result `(x,x)` must contain only equal pairs. Repeated inspection of a binding must preserve any embedded choice ID.

**Interaction with evaluation.** Specify what happens when a lifted function inspects a hole already bound by an earlier guard. It could generate another split and let search reject incompatible alternatives, consult the substitution or resume a suspended computation. These choices affect the interface, cost and whether a redundant inspection consumes fuel.

Start with a persistent reference substitution. Prove that solutions after unification are exactly the old solutions whose interpretations of the two terms agree. Use this specification to validate later union-find and descendant-ID optimisations.

## 8. Higher-order functions and sharing

*D27 · line 187*

| Expression | Expected pairs |
|---|---|
| `let f := fun _ => coin; (f (), f ())` | 00, 01, 10, 11 |
| `let x := coin; let f := fun _ => x; (f (), f ())` | 00, 11 |
| `let f := (fun _ => 0) <\|> (fun _ => 1); (f (), f ())` | 00, 11 |

Here 01 abbreviates `(0,1)`. A function body may allocate fresh choices on each invocation. A captured choice and a choice between closures need identities fixed at construction. Eta-expansion must preserve this distinction.

There is also a limit to generic embedding of functions.

```lean
def f (_ : Bool) : Bool := true

def g (x : Bool) : Bool :=
  match x with
  | true  => true
  | false => true
```

Lean proves `f = g` by function extensionality and case analysis. A syntax-directed lift preserving the displayed match can return true for `f failed` and failure for `g failed`. A single Lean function of type `(Bool → Bool) → (Bool.L → Bool.L)` cannot distinguish equal inputs this way. The transformation needs access to definitions or an explicit lifting policy.

Initially support available lambdas, registered lifts, explicit rigid adapters and combinators with known rules. State higher-order adequacy using a relation on supported applications.

## 9. Proof-carrying and indexed types

*D21, D26 · lines 201–208*

```lean
structure Interval where
  lo : Nat
  hi : Nat
  valid : lo ≤ hi

structure SortedList where
  xs : List Nat
  sorted : xs.Pairwise (· ≤ ·)
```

Proof irrelevance permits erasing proof data in computation. The logical invariant still restricts the inhabitants. A free `Interval` must never yield endpoints `(5,2)`. The sorted-list predicate requires more than a linear arithmetic atom. Arbitrary structure invariants may be undecidable.

Support `Fin n` explicitly with known `n` and bounds `0 ≤ x < n`. Admit other subtypes and structures through checked constructors, constrained generators or registered predicate translations. Require a way to recover a valid original inhabitant from a successful ground result. Treat `Decidable p` as a Boolean only where its connection to `p` is preserved.

For indexed families, start with length-indexed vectors. Known indices constrain constructors, but dependent matching can insert extra discriminants needed to type each branch. Preserve these relationships when reconstructing matchers. Pattern-shaped result indices alone do not settle this.

The skeleton requirement `[Nonempty α]` also excludes a meaningful failed computation at `Empty`. A lifted type could represent that failure even though no ordinary skeleton value exists. Document this restriction or provide a special elaboration path.

## 10. Checked constraint solvers

*D13–D19, L12 · lines 257–360*

Untrusted solvers producing checked deductions are a strong fit for Lean. The following obligations belong in the checked interface.

### 10.1 Step semantics and scope

The proposed judgement is sound for additive deductions.

$$
\Gamma \models \exists \bar y.\ A_1 \lor \cdots \lor A_n
$$

Retain the original constraints in each branch as $\Gamma \land A_i$. Project genuine fresh variables away and the union preserves the original solution set. An empty list of alternatives refutes the branch.

This proof does not license deletion of original atoms, replacement by a simplified store, commitment to one witness or leakage of local variables. From truth one may derive $\exists y.\ y=0$. This gives no authority to set an existing query variable to zero. Enforce freshness, sort, scope and ID ownership during checking. Check any transfer from derived equality to the decision map.

CHR simplification needs the stronger store-equivalence invariant in the draft. Replay against a verified store or reconstruct its history. An untrusted cache alone cannot justify removing constraints. A heuristic guard may steer proposals only when the checker independently validates their logical consequences.

### 10.2 Model checking

```lean
modelSound : ∀ Γ m, checkModel Γ m = true → Satisfiable Γ
```

This suffices to certify existence. If the driver uses the supplied model to instantiate answers or commit decisions, require the stronger statement below.

```lean
modelSound : ∀ Γ m, checkModel Γ m = true → Models m Γ
```

A single satisfying model still does not cover every solution. Preserve residual constraints when reporting a symbolic answer.

### 10.3 Interpretation and registration

Define the signature, well-formedness, atom denotation and interpretation of a branch before defining solver correctness. Parameterise `Entails` and `Models` by the same interpretation the driver uses. Prevent registration from changing existing meanings. Reject malformed certificates and keep undecodable constraints unresolved. Any future use of `entails?` that can release or prune computations needs checked evidence.

### 10.4 Heterogeneous state

`Theory` refers to `Branch` while the branch contains states whose types are supplied by the theories. Break the dependency with a read-only view.

```lean
structure BranchView where
  decisions : Decisions
  atoms     : Array Atom

structure Theory where
  State : Type
  init : State
  propagate :
    Nat → BranchView → State → Atom → State × List Step
```

Index the private driver state by a fixed registry or provide a typed heterogeneous representation. A structure containing `State : Type` can live in `Type 1` while first-order atoms and lifted data remain in `Type`.

### 10.5 Combining theories

Local satisfiability implies global satisfiability only under suitable compatibility assumptions. Initially enforce independent domains and exclude mixed casts as proposed. For shared sorts, require a common model construction, a proved combination procedure or a combined solver. Equality exchange alone is no general guarantee for arbitrary extensions.

### 10.6 Bounding the entire driver

A solver can repeatedly derive `x ≥ 0` from itself or continually introduce fresh existential variables. Every individual call can terminate and every certificate can be valid while the driver keeps generating work. Bound the entire propagation queue, including wake events, new steps, fresh variables and solver splits. Charge work to a decreasing global resource and preserve unresolved obligations on exhaustion.

## 11. Arithmetic

*D9, D15, D16 · lines 234–255 and 301–320*

Keep native known numbers and symbolic expressions for unknowns. Test recursive matching on symbolic successors early.

- **Natural subtraction.** The branches `x = y + z` and `x < y ∧ z = 0` are correct when `z ≥ 0`. Apply natural-number invariants to solver-created variables too.
- **Boolean equality.** Reconcile enumeration through generic `BEq` with the specialised arithmetic table. Symbolic `Nat.beq` should produce complementary constraints where supported. Arbitrary `BEq` instances need not coincide with propositional equality.
- **Rational contradictions.** Combining `x ≤ 0` and `x ≥ 1` gives `0 ≤ −1`. Accept inconsistent non-strict bounds as well as strict contradictions, or specify a checked normalisation to the advertised form.
- **Integer certificates.** Separate soundness of accepted certificates, completeness of the calculus and eventual discovery by a particular solver. State side conditions such as a positive divisor for rounding. Initially allow `unknown` until the search argument is established.
- **Complexity.** Distinguish certificate traversal from arithmetic bit complexity. Large coefficients and intermediate expressions matter.
- **Nonlinear terms.** Enumeration can eventually reach each finite witness over countable domains if scheduling is fair. It need not establish unsatisfiability. Rational and real linear feasibility agree for rational coefficients, but enumerating rationals does not enumerate real solutions.

## 12. Search results and completeness

*D12, D23, D25 · lines 118–122, 220–224 and 427*

For `coin + coin` the semantic set is `{0,1,2}`. Four successful decision paths yield the sequence `[0,1,1,2]`. Specify whether the public API returns derivations, distinct values or symbolic regions. A sequence of derivations with residual constraints works well if its meaning is the union of the represented sets.

Stable program IDs may support once-only reporting of pure constructor paths. Solver paths can change across rounds. For instance an earlier answer `x > 2` can later appear as `2 < x ∧ x < 5` and `x ≥ 5`. A solver can also avoid an earlier split entirely. Defer general symbolic deduplication or define exactly which overlaps are allowed.

Budget cuts and unresolved solver obligations can coexist. Preserve the information independently.

```lean
structure SearchStatus where
  narrowingCut : Bool
  budgetCut    : Bool
  undecided    : Bool
```

Derive exhaustiveness only after all relevant work is accounted for. Distinguish verified nonempty answers from unresolved candidates.

A finite evaluation tree for each fuel does not guarantee fairness when restarts also impose node limits. A growing left subtree can repeatedly consume a depth-first budget before a fixed right branch is visited. Finish each bounded round, resume pending work or prove a fair schedule across all resource dimensions. Deterministic parallel budget splitting needs the same argument.

Specify whether a maximum fuel of five runs rounds `1, 2, 4, 5`. The regression plan relies on reaching non-powers of two.

## 13. Encapsulated search

*D24, Q8, Q11*

Requiring exhaustive inner search before returning a collection protects against premature observations such as `isEmpty`. Outer variables introduce a separate issue.

```text
let x := free
let ys := collect (if x == 0 then 1 else failed)
return (x, ys)
```

The outer answer needs two regions, `x = 0` with `[1]` and `x ≠ 0` with `[]`. Now consider a local witness.

```text
let x := free
let ys := collect (
  let y := free
  guard (y + y =:= x)
  return y
)
return (x, ys)
```

Over naturals, the empty case requires $\neg\exists y.\ 2y=x$. Negating a single atom while leaving `y` free gives a different condition. Correct handling requires existential projection, an equivalent quantified representation or an explicit unresolved result. Q8 therefore affects semantics in some capsules.

Specify whether collections are lists, bags or sets, whether ordering and multiplicity are observable, how residual constraints are represented and how local variables stay scoped. A search may be finite for every ground outer assignment without a uniform bound. Start with closed capsules or ground external dependencies.

## 14. Strictness and cost

*D4, D11, L10, Q2, Q6*

Suspending choice children avoids evaluating both alternatives up front. Ordinary strict constructor fields can still force expensive deterministic prefixes. For instance `first (1 :: expensiveTail)` can compute the tail even though the matcher ignores it. Measure work performed before the first answer as well as branches visited.

Benchmark `Unit → T` against `Thunk T` under repeated demand and early abandonment. Measure retained memory, recomputation and allocation. Cached path hashes reduce hashing costs, while equal paths reconstructed across rounds can require linear equality checks. Separate ordinary Lean’s zero-overhead requirement from the empirical goal of near-native deterministic execution inside logic mode.

## 15. Recommended prototype sequence

1. **Small semantic kernel.** Hand-lift Booleans, Peano naturals, lists and pairs. Include shared choice, failure, holes, fuel, guards and acyclic persistent substitutions.
2. **Core proofs.** Establish deterministic adequacy, search soundness, sharing, fuel refinement, stability of exhaustive answers, completeness in the supported fragment and finite-term unification correctness.
3. **Elaboration experiments.** Run the following cases both on new declarations and on imported definitions before investing heavily in solver infrastructure.
4. **Explicit rigid adapters and arithmetic.** Add known native numbers, symbolic linear terms, checked propagation, rationals and then integers.
5. **Broader Lean integration.** Introduce `Fin n`, selected subtypes and indexed families, more higher-order combinators and automatic derivation.
6. **Advanced search.** Add parallel strategies, capsules, CHR, mixed theories and performance optimisations after the underlying contracts are stable.

| Elaboration experiment | What it exercises |
|---|---|
| `Bool.not` | Basic matching |
| `List.append` | Structural recursion |
| `List.zip` | Multiple scrutinees |
| `List.take` and `List.drop` | Mixed argument types and symbolic numbers |
| `List.map` | Higher-order lifting |
| `List.foldl` | Higher-order recursion with an accumulator |
| Nested patterns and lexicographic comparison | Matcher extraction and structural evidence |
| Mutually recursive pair | Declaration generation |
| Tree containing lists of trees | Nested induction and `SizeOf` generation |

## 16. Regression suite

These are schematic queries. Assume `coin` produces zero or one, `ignore` returns one, and `x` and `y` are fresh with the indicated types. Assertions about exhaustiveness assume sufficient resources.

| Query or property | Expected observation |
|---|---|
| `ignore failed` | 1 |
| `ignore free` | 1, exhaustive |
| `first (1 :: failed)` | 1 |
| `let x := coin; (x,x)` | Only equal pairs |
| `let f := fun _ => coin; (f (),f ())` | All four pairs |
| `let x := coin; let f := fun _ => x; (f (),f ())` | Only equal pairs |
| Shared choice between constant functions | Only equal pairs |
| `x =:= x` | Success without enumeration for a fresh variable |
| `x =:= succ x` | Failure |
| `xs =:= 1 :: xs` | Failure |
| `x =:= y; y =:= x` | Success |
| `x =:= [1]; y =:= [2]; x =:= y` | Failure |
| `x =:= y; x =:= [1]; y =:= [2]` | Failure |
| `x =:= coin; (x,x)` | Only equal pairs |
| `x < x` over rationals | Exhaustive failure |
| `2*x =:= 1` over integers | Exhaustive failure |
| `2*x =:= 1` over rationals | `x = 1/2` |
| Two copies of a shared guard | One logical assertion |
| Independently created identical guards | Two distinct guard identities |
| Solver deriving the same atom repeatedly | Bounded termination |
| Invalid solver certificate | No unjustified answer or pruning |
| Existing variable proposed as fresh | Rejected |
| Exhaustive result at fuel n | Same semantic answer set at all larger budgets |

Generate permutations of equivalent constraint conjunctions and compare the represented solution sets. Retain the draft’s ID-collision regression and exact fuel tests after fixing the fuel convention.

## 17. Feasibility and conclusion

| Component | Assessment |
|---|---|
| Lifted algebraic types, suspended pull-tabbing and pure supplies | High confidence |
| First-order structural narrowing and bounded search | High confidence |
| Finite-term unification | Feasible with substantial proof work |
| Checked linear arithmetic | High confidence in certificate checking |
| New first-order logic declarations | Reasonably high confidence |
| Automatic lifting of imported structural definitions | Significant engineering uncertainty |
| Higher-order lifting | Feasible with explicit restrictions |
| General dependent-type lifting | Current claims too broad |
| Extensible certified theories | Feasible with revised interfaces |
| General encapsulated search | Substantial research work |
| Near-native performance | Requires measurements |

**Proceed with the first-order core.** The most useful early demonstration would combine a shared choice, a finite-term unifier and a proof that an exhaustive search remains exhaustive as resources grow. In parallel, test whether the elaborator can reconstruct structural recursion for imported `List.zip` and `List.foldl`. Those experiments address the largest independent semantic and engineering risks.

## References

- Timothy Barbour, *Logic programming for Lean 4 via the KiCS2 transformation*, supplied `DESIGN.md`, 12 December 2026.
- Lean Language Reference, [Definitions](https://lean-lang.org/doc/reference/latest/Definitions/Definitions/), [Recursive definitions](https://lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions/) and [Elaboration and compilation](https://lean-lang.org/doc/reference/latest/Elaboration-and-Compilation/).
- Lean Language Reference, [Inductive types](https://lean-lang.org/doc/reference/latest/The-Type-System/Inductive-Types/), [Pattern matching](https://lean-lang.org/doc/reference/latest/Terms/Pattern-Matching/) and [Propositions](https://lean-lang.org/doc/reference/latest/The-Type-System/Propositions/).
- *Theorem Proving in Lean 4*, [Axioms and computation](https://lean-lang.org/theorem_proving_in_lean4/Axioms-and-Computation/), on function extensionality.
- [KiCS2: A New Compiler from Curry to Haskell](https://www.informatik.uni-kiel.de/~mh/papers/WFLP11_KiCS2.pdf) and [Implementing Equational Constraints](https://www.michaelhanus.de/papers/PADL13.pdf), for background on the original transformation.

