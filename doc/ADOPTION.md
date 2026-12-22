# Adopting the CLeaP architecture principles

15 December 2026 · Proposed work following [Step 3i](reports/REPORT-3i.md) · [Architecture guide](ARCHITECTURE.md)

**Start A1 and S1 independently.** The first deliverable for Q12 is a Lean module defining a source language and a derivation relation. An additional theorem about a lifted program, a reference unifier or a new evaluator for the same generated tree cannot substitute for that deliverable.

This is a sequence of reviewable changes. None of the proposed modules, commands or tests below is assumed to exist. The baseline is [572b02b](https://github.com/trbarbour/cleap/tree/572b02bcac89836a23052029048bcfa811a36751). Retain the existing [checks](CHECKS.md). Record each accepted obligation in [TRACE](TRACE.md) with a declaration, test or named open issue. Move proposed L13–L22 into [DESIGN](DESIGN.md) as decisions are adopted. Keep proof status separate from the target.

| Work | Depends on | Evidence required before proceeding |
| --- | --- | --- |
| A1. Audit and constructivity | Existing audit | A transitive inventory and enforced rules for classified declarations |
| S1. Independent source rules | No runtime change | Source-only proofs of sharing, freshness and non-strictness |
| S2. Translation validation | S1 | A paired source/target theorem and a rejected faulty translation |
| R1. Open answers | Current Peano connection | A finite run representing an infinite relation and an exhaustive negative control |
| R2. Sort-safe products | R1 and a chosen state invariant | Joint model, merge preservation and a two-coordinate exactness theorem |
| E1. Evidence and tier 2 | A1 and explicit demand rules | Stable proof interface, correctly checked preconditions and honest diagnostics |
| F1. Fairness and cost | A stated source fragment and scheduling assumptions | Finite-derivation coverage and one mode-specific cost theorem |
| C1. CLP, capsules and optimisations | R2 plus the relevant observation and progress laws | Checked model transformations and preservation under the exposed observations |
| [L25–L26. Module boundaries](TASK-MODULES.md) | Start at the foundations alongside other work | Public client proofs, deliberate failures, unchanged audit coverage and measured propagation on both sides of a boundary |

R1 may start alongside S1. It becomes a source-language result only after a correspondence theorem. The audit inventory may initially record existing exceptions. New verified claims must state their actual assumptions.

## A1. Audit and constructivity

**First PR.** Separate the current [generated audit](../Cleap/Meta/Audit.lean) into the structural check, the zero-axiom computation check up to declared boundaries and a whole-dependency axiom report. The last walk must traverse rigid callees, helpers, instances and generated proof bundles. Record the dependency path to each unexpected axiom. A rigid name registered elsewhere must not hide an edge in a theorem's dependency graph.

Use these fixtures.

* An axiom-free structural definition passes the strictest check.
* A normal rigid wrapper around `Nat.gcd` reports its actual dependencies. Its recursion form alone does not fail the generated wrapper.
* A disallowed axiom behind a rigid wrapper is detected before and after registering a separate call to the same name. Include an indirect helper and a proof depending on the wrapper. Isolate such fixtures outside production modules.
* A computational result using a noncomputable decider fails the executable requirement. A proof-only dependency receives the correct logical classification.

**Second PR series.** Pin the current dependency sets first. [Correspondence](../Cleap/Tests/Correspondence.lean) records choice in the sound halves for addition and its absence in the complete halves. [Milestone](../Cleap/Tests/Milestone.lean) records it in `answers_iff`, `search_exact` and `search_has_instance`. Use these as starting points. Follow dependencies down to the first avoidable use. In [wellScoped_add_alias](../KicsLean/Unification.lean), investigate a decision procedure for `Dep` under well-scopedness. A bounded occurs check needs an adequacy proof before it can replace a proposition test, especially at its conservative fuel limit.

Prefer an explicit witness, a proved decision procedure, or induction over finite structure. Remove blanket classical openings and tactics in migrated modules. Maintain a decreasing list of named exceptions with reasons and a next step. Fail CI on new unapproved dependencies. Close A1 for the verified core only when the list there is empty and transitive checks permit at most `propext` and `Quot.sound`. Keep stricter existing rules. Users may still import ordinary external Lean code with a clearly disclosed assurance level.

## S1. Independent source rules

**Proposed first task for an implementer.** Add a source-only module such as `Cleap/Source/Core.lean`, its rules and tests. Start with Lean and minimal data definitions. Do not import the generator, the lifted runtime, `KicsLean.answers`, probes, search or decision maps into this layer. Check this dependency direction in CI. A bridge module may later import both sides.

1. Define a small typed syntax and an explicit binding context. Begin with a two-element data type, pairs, variables, let, choice, failure and a case expression. Use an intrinsically scoped variable or a proved lookup judgement. Define weakening and fresh extension. Include the ability to demand just one component.
2. Define a judgement of finite derivability. One suitable model uses partial constructor values ordered by information, including a bottom approximation available for an undemanded expression. A let chooses **one** approximation of its bound expression for the body. Variable uses may observe compatible parts of that same approximation. A choice obtains a non-bottom observation from a single arm. Failure has no defined constructor observation. Case inspects only the demanded constructor. Give pairs independent field demand.
3. Specify when an observation counts as a total ground answer. Bottom is never a successful ground answer. Neither an operational fuel cut nor a proof-search timeout is a source value. If a different account of demand is used, prove the same distinguishing examples.
4. Prove the following results by the source rules alone. The examples are schematic. `coin` abbreviates a fresh evaluation of `zero <|> one` each time it occurs.

| Expression | Required total observations |
| --- | --- |
| `let x := coin; (x,x)` | Exactly `(0,0)` and `(1,1)` |
| `(coin,coin)` | All four pairs |
| `let x := failed; zero` | Exactly zero |
| `let x := failed; x` | None |
| `fst (zero,failed)` | Exactly zero |
| `let p := (coin,failed); (fst p,fst p)` | Exactly the diagonal |
| `let x := coin; let x := one; x` | Exactly one, with no accidental capture |

**Acceptance.** Prove both inclusions or an equivalent iff for these examples. Prove stability under consistent renaming and weakening by an unused binding. Include a short derivation explaining why evaluating a let eagerly to a total value would fail the third example and textual substitution would fail the first. No executable enumerator is required to finish this task.

**Next source slice.** Add first-order function clauses and structural recursion, followed by typed fresh variables, strict equality constraints and guards. Specify fresh variables as logical unknowns related by a common assignment, keeping them distinct from nondeterministic branch selection. Allow a finite symbolic answer to denote many ground observations. Extend the declaration of observations before adding closures, capsules, higher-order answers or negative goals. Keep ordinary tier 1 demand and tier 2 grounding as separate source rules.

## S2. Translation validation

Begin with two hand-written source syntax trees for the shared and independent coin examples. Pair each with an actual generated query. State and prove the following **schematic** obligations with explicit types and contexts in Lean.

* If the target has a successful instance at any fuel, there is a corresponding source derivation.
* For each finite source success there is sufficient target fuel and a compatible assignment producing that same observation. Prove persistence at larger fuel or record the precise condition under which it follows.

Do this before appealing to the scheduler. A hand-paired theorem verifies a pair of artifacts. To make a claim about the user's declaration, add a separately reviewable correspondence from its resolved source to the syntax tree. Preserve binding identity, implicit and instance arguments, tier and evaluation sites. State the remaining trusted extraction step explicitly. Avoid deriving both sides from a single already-transformed case tree.

**Negative control.** Replace the generated sharing of `x` with two fresh choices. Prove that the mutant admits `(0,1)` and that the source excludes it. A failing tactic alone is insufficient. Reverse the mutation to detect lost answers. Later add a closure whose captured choice is shared but whose local choice is fresh at each invocation.

**Arithmetic extension.** Generalise `sumTwo` to ground target `k`. Given `a+b=k`, assign the two distinct roots, bound addition and guard demand, and derive success for every sufficiently large fuel without mentioning a concrete run. Combine this with [eventual coverage](../KicsLean/SearchSound.lean) by taking the maximum of the success and coverage thresholds. Keep the existing kernel computation of counts and answers as an operational regression. A change in traversal order should leave the denotation theorem intact.

## R1. Open answers

Use the current connected Peano type. The proposed surface example is

```lean
@[logic] def positive : N :=
  let x : N := free
  let y : N := free
  (x =:= N.succ y) &> x
```

Prove that a specified bounded run exhausts, yields one residual answer with a hole and covers `v` iff `∃ n, v = N.succ n`. Supply an explicit valuation construction for each `n`. Prove every answer has an instance and every instance satisfies the relation. Counting answers or testing finitely many numbers is insufficient.

Replace the equality with `x =:= N.succ x`. Prove exhaustive emptiness for finite trees, including the occurs-check path. Force a separate node-budget cut and check that this run cannot claim exhaustive failure. Keep cyclic rational trees out of this specification.

## R2. Sort-safe products

1. Mechanise the incompatible alias from [the guide](ARCHITECTURE.md#4-design-representations-around-the-hard-operations). Demonstrate that structural well-scopedness admits the alias and that the proposed compatibility invariant rejects it. Retain a positive same-sort control.
2. Prototype a closed product signature. Compare indexed terms with a well-formed image of raw syntax. Select on proof complexity, decoding, sharing and runtime cost. Establish sort-preserving context extension, child formation and aliasing, then constructor merging and guard application. Test a contradiction in the second field after a successful first field.
3. Revisit the quantifiers of `Completes.has_instance` in [Completeness.lean](../KicsLean/Completeness.lean). Carry compatibility through the local theorem and search induction or prove the theorem over reachable states. Produce one coherent, map-satisfying model from canonical classes and sorted witnesses. Include a nested product with repeated fields.
4. Return `(x,y)` from R1. Prove membership iff `a = succ b` for arbitrary coordinates `(a,b)`. Return `(x,z)` with fresh `z` and prove membership iff the first coordinate is positive. Check that `(1,7)` separates the two. Follow with `x =:= y` returning a diagonal.

Delay a general subsort hierarchy until a concrete example demonstrates why a typed embedding and a constraint are insufficient. Before accepting a proposed hierarchy, test ambiguous common subsorts, inconsistent restrictions and path-independent coercions.

## E1. Evidence and tier 2

Give each query an inspectable inventory of available proofs, unresolved obligations, rigid callees and transitive assumptions. Keep single-round execution, refinement, goodness, source correspondence and exactness distinct. Permit manually supplied proofs of the same fixed statements. Enforce expected capabilities for named examples in CI.

* Replace broad proof search with per-construct lemmas and explicit composition. Use [e2b and e2c](../Cleap/Tests/Combinations.lean) as a performance pair. Aim for both to acquire evidence under default settings. Keep a separate deterministic unsupported example. Record heartbeat exhaustion as a resource outcome.
* Prototype a surface request for checked proof arguments to [rigidDec and rigidDec2](../KicsLean/Rigid.lean). No placeholder axiom. Check a positive ground call, a negative call, a shared choice containing both, and an insufficient-fuel run. A negative precondition fails only its own branch. Reject noncomputable decision procedures and dependent result types outside the supported fragment.
* Check the actual resolved instance and implicit arguments after generation. Use a noncanonical numeral instance, a nondefault multiplication instance and a Boolean comparison that disagrees with equality.
* Contrast rigid identity on a free Boolean, which can finish, with grounding an unconstrained Peano number, which has arbitrarily deep successors. Preserve failure and cut distinctions in both orders.

## F1. Fairness and cost

State separately the resource order, the observation preserved by refinement and hypotheses on solvers. Start with finite branching and no external theories. Prove a bound on abstract inspections for forward addition and relate it to actual recursion fuel. Include a test with fixed fuel and insufficient nodes, then fixed nodes and insufficient fuel.

Construct a finite answer behind a growing competing branch. Show why increasing fuel alone need not reach it. Prove eventual discovery for a specified fair schedule with increasing budgets. Add a conjunction in which an early left solution has an unbounded right search but another left solution has an immediate right success. Check that a fair strategy visits the latter. Document weaker guarantees for depth-first strategies. Measure nodes, allocations and repeated work separately from logical steps.

## C1. CLP, capsules and optimisations

Before adding each solver, write its model relation and prove the checker laws for derivation, splitting, closure and model validation. Reject a false certificate, retain a timed-out branch as unresolved, and test projection of `x = succ y` over naturals. When projection is unavailable, preserve the residual relation or report the capsule undecided under D24.

Before an ordered collection API or an optimisation that changes multiplicity, settle D23–D25 together. Test `zero` against `zero <|> zero`, swapped branches, a repeated fuel round, an outer choice shared with a capsule and an unfinished inner search. Check counts and order exactly where promised. For parallel evaluation vary worker completion order. For an optimisation, record the effect precondition and exhibit a counterexample when it is removed.

## Completion record

For each merged slice record the source fragment, visible observations, theorem names, dependency profile, resource assumptions, counterexamples and remaining gaps. Link the evidence from TRACE. Keep example-specific proofs labelled as such. Only claim a general property when the statement quantifies over the promised fragment and its premises are supplied by the implementation.
