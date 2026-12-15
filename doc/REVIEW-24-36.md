# Cleap design review after Step 3i

15 December 2026 · [main at 572b02b](https://github.com/trbarbour/cleap/tree/572b02bcac89836a23052029048bcfa811a36751) · follows [the previous review](REVIEW-19-22.md)

**Keep the generated Lean approach and accept the arithmetic milestone. Make an open answer the next proof target.** Cleap can now take a surface query through generated recursion, narrowing, unification, guarding and iterative search to an exact theorem about its source solutions. That is enough to justify continuing with this architecture. The next risk is whether a single reported answer can stand for an entire family of **jointly well-typed** solutions. A larger ground arithmetic example would tell us little about that.

I would defer committing to the universal term representation proposed in [REPORT-3i §5](reports/REPORT-3i.md#5-recommendations). There are two independent obstacles. The transport interface requires an inverse on the whole reference type. The search interface quantifies over maps that can identify holes of incompatible types. The second problem persists even with perfect per-type encoders and ground witnesses.

## What changed since #23

| Merged PRs | Design judgement |
| --- | --- |
| #24, #25 | The indexed-family rejection closes the previous admission gap, including nested occurrences. Keep the conservative reachability bound. The [brief](TASK-3i.md) usefully separates denotation, actual search and negative controls. |
| #26, #27 | The split between computational maps and law proofs is worth retaining. It keeps logical dependencies out of the executable definitions and makes the cost of adding a reference explicit. |
| #28, #32 | Putting constraints in ordinary logic definitions gives queries the same translation path as other code. Keep declaration-local operator parsing. |
| #29, #30, #31 | The strongest change is the ability to validate a particular generated recursion against an independent Lean function, then use that result inside a query proof. Generating the evidence for arbitrary definitions remains open. |
| #33, #36 | Real search now exercises sharing through closures, aliases and calls. The cut and sharing controls are useful precisely because a plausible set of ground values can hide either error. |
| #34 | Rigid calls make the language much more useful. They also change demand, the meaning of negative results and the scope of the audit. Make all three visible to callers. |
| #35 | Shared witness recipes solve a construction problem. The remaining problem is compatibility of all the demands placed on one logical variable. |

I checked the merged PRs, their changed files and GitHub workflow results, and traced the relevant definitions, proofs and tests at the revision above. Each of the 13 PR heads had a successful workflow run. I did not run Lean or Lake locally. The counterexample and proposed acceptance tests below are design arguments and test specifications. I found no contradiction in the proved arithmetic result.

## 1. What the exactness result buys us

[Correspondence.lean](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/Cleap/Tests/Correspondence.lean#L145-L193) proves that the generated `add` commutes with translation to the reference for **every fuel and lifted input**. Its recursion-unit proof handles choices, guards, holes, failure and cut. The value-level soundness and sufficient-fuel completeness lemmas then relate the result to the source skeleton, which is separately equated to the ordinary `addP`. This is a strong pattern for translation validation. A generator bug that changes the recursive call has to survive an equation about its output checked by Lean.

There are limits to how far that pattern has been automated. T8 uses an explicit induction and the wrapper proof recurses on fuel. The reusable result is the *form* of validation. The brief's [T8 automation goal](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/doc/TASK-3i.md#L236-L244) still deserves a second example generated without writing another function-specific induction by hand.

[Milestone.lean](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/Cleap/Tests/Milestone.lean#L101-L208) establishes three different facts.

* T2 computes a real run. With fuel cap 8, the executed rounds are 1, 2 and 4. It checks exhaustion, the three values and satisfaction of the returned maps. [The scheduler](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/KicsLean/Search.lean#L528-L555) stops early. Calling this “8 rounds” in the timing table obscures what was checked.
* T1 characterizes the denotation by the source equation. Its forward direction gets a common untyped ground meaning from unification. Here the right operand is the numeral two, so it pins that meaning to a decodable number. This is exactly where an unrestricted appeal to typed equality would have been unjustified.
* T3 quantifies over instances of the actual answers. T4 separately rules out empty answers. The low-fuel run and the `add x x` mutant check that the test can distinguish incomplete search and unintended sharing.

**T1 has a search-free statement and a search-dependent proof.** Its reverse implication uses `covered_of_le`, which reads T2, then `Refining.search_answers`. T3 uses `answers_sound` and the same coverage lemma. There is no circularity. The cost is that a change to scheduling, counts or ordering can break a proof of a fact that is independent of the scheduler.

I would split off a theorem for arbitrary ground target `k`. Given `a + b = k`, assign `a` and `b` to the two distinct roots with `Valuation.ofRoots`. Use [the completeness lemmas for addition, equality and ensure](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/KicsLean/SemLemmas.lean#L151-L174) to show that **every sufficiently large fuel** yields `a` under this valuation. Prove a bound on the guard's demand as well as the addition's demand, since the guard term itself depends on fuel. Keep T2 as a separate operational regression.

That quantifier pays for itself. [Refining.search_exact](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/KicsLean/SearchSound.lean#L92-L108) supplies coverage from some threshold onward, whereas `answers` only asks for success at *some* fuel. Given eventual success, take the maximum of the two thresholds. This derives source coverage for **any** exhaustive run, without enumerating its answers or assuming that a value at one fuel persists automatically. A general theorem that the approximation order preserves semantic values would also bridge this gap.

## 2. A counterexample to the straightforward extension of S3

This is the main reason to settle the model before generalizing the unifier. [Completes.has_instance](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/KicsLean/Completeness.lean#L731-L748) must work for **every** well-scoped map under which a good term probes to a value. The map need never have been produced by searching that term. Today [the number and Boolean proofs](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/KicsLean/Completeness.lean#L706-L722) can both fill an undecided hole with constructor 0 of arity 0. That coincidence disappears with products.

Consider the following proposed test for a future product instance. Use distinct program roots `i` and `j` and the usual structural product encoding. Write `N` for the Peano type.

```text
t  = (hole i, hole j)       of type N × (N × N), lifted
D  = [i ↦ alias j]
```

1. Both roots are in scope in the empty map. The one-way alias is acyclic. [wellScoped_add_alias](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/KicsLean/Unification.lean#L362-L367) admits it without a sort premise.
2. [Number resolution](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/KicsLean/Search.lean#L244-L252) follows the alias and returns an undecided hole at `j`. [Pair resolution and probing](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/KicsLean/Search.lean#L393-L413) also return a hole at `j` for the second field. The outer product therefore probes to a value.
3. A single `σ j` would have to decode both as a number (zero fields or one field) and as a pair (two fields). No such ground tree exists. The two types are individually inhabited, and the original roots were fresh.

This rules out extending the current contract with ordinary componentwise goodness, the existing probes and structural decoding. **The example concerns a future product instance.** The surface program need never create this alias. Proving that fact about reachable maps is exactly the missing step. Strengthening only the source freshness theorem or choosing a better default leaves the universal quantifier over `D` untouched.

### What I would change

Keep the executable map initially. Add a proof-level context recording the sort of each live data root and the role of choice IDs. Derive child sorts from the parent's constructor and field position. Distinguish ordinary branch selection from a constructor decision used for narrowing. A constructor number and its arity alone do not determine its field sorts.

* Define compatibility of the context with a map. Aliases preserve sort, constructor decisions match their signature, and every exposed child has the corresponding field sort. Extend the context as new sites become live, with a weakening lemma for old facts.
* Prove preservation through **all** search children, especially guard insertion and merging two already decided constructors. Splitting supplies gives fresh sites. The field and alias rules give them consistent meanings.
* Require compatibility in the local instance theorem, or prove that theorem for reachable states carrying the invariant. Thread it through the search induction. A predicate only on the initial term cannot exclude the map above while admitting that term.
* Build a model once per canonical undecided class from its sort's recipe. Prove coherence, map satisfaction and decoding for every demanded field simultaneously. Two occurrences of a shared hole must use the same completion.

First pin the example as a rejected context/map combination. Then accept a same-sort alias, a pair of independent holes and a pair with one shared component. Check that incompatible decisions in the **second** field of a merge fail even if the first fields agree. This tests more than the existence of one default pair.

## 3. Retain transport, change what it ranges over

[RefIso and ValIso](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/KicsLean/Transport.lean#L26-L44) require both round trips. In particular, `toRef (ofRef r) = r` for **every** reference term. [probe_value](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/KicsLean/Transport.lean#L103-L110) actually uses that direction. A constructor-preserving encoding of Peano terms cannot produce a two-field product node. Mapping that node to failure on the way back breaks the round trip. The ground-value analogue is even clearer. Two Boolean values cannot be in bijection with all ground trees.

There is a second distinction. `GTerm` represents a completed valuation tree. A reference for execution must also represent choices with their IDs and alternatives, guards, holes, failure and cut. Erasing them into a ground tree before probing loses exactly the information the sharing regressions protect.

I would prototype **one typed product reference** before choosing the general representation. Compare these designs against the same proof obligations.

| Design | What needs proving |
| --- | --- |
| A family of reference terms indexed by a first-order sort, with constructor signatures | Exact round trips at each sort. Specify how choice alternatives outside the advertised range are represented, since the current alternatives are functions on all naturals. |
| A common raw syntax with a well-formed subset per sort | Inversion on the image plus closure under probing, narrowing, guard processing and unification. A partial decoder needs a proof that successful reachable values decode. |

Either design can share the recursion over field lists. Both still need the map invariant in section 2. Start with closed sorts and explicit field signatures. There is no need to expose Lean indexed inductives in the source language to index the internal proof.

Treat `@[logic_ref]` as an optional way to select a **checked** connection. Require laws for constructor order, child numbering, narrowing and embedding as well as the inverses. A bijection that swaps the two constructors of a Boolean-like type can satisfy both inverse laws. Interpreting it with the old branch order would then change a match. [The existing shape matcher](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/Cleap/Meta/Connect.lean#L75-L90) keeps a much smaller, predictable domain. I would wait for a second implementation of the same signature before making registration public.

## 4. What a user may conclude from a successful elaboration

The design document should distinguish the following capabilities. They answer different questions about a query.

| Evidence available | Consequence |
| --- | --- |
| Lifted syntax and a `Normalize` instance | A bounded `searchAt` can run. Its flags describe that traversal. |
| A query bundle `q.R` | Monotonicity in fuel. Iterative search is available. The generic early-stop justification also uses lawful probing. |
| Semantic instances and `∀ n, Good (q.R.run n root)` | The [search theorems](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/KicsLean/SearchSound.lean#L60-L108) give sound instances, non-vacuity and, with lawful probing and exhaustion, eventual coverage. |
| Source correspondence and a sufficient-fuel argument | A theorem about the source relation, including when an empty exhaustive result establishes absence of a solution. |

[Probe generation](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/Cleap/Meta/Connect.lean#L314-L341) skips mutual type groups and can [roll back](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/Cleap/Meta/Connect.lean#L418-L438) on elaboration failure. Qualify the report's “every other first-order type” accordingly. Preserve the failure reason as `emitEvidence` already does. Likewise, [groundWitness](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/Cleap/Meta/Admissible.lean#L189-L216) constructs a root value, while `admissible` checks every reachable type. A witness of `List Empty` can be `[]` even though the `cons` branch cannot be completed. Keep those checks separate.

### Goodness and proof generation

I agree with dropping a duplicate native **definition** of goodness. [Transport.completes](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/KicsLean/Transport.lean#L126-L146) already defines it through the reference. Retain D22's obligation to **prove** it for generated code. [sumTwo_good](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/Cleap/Tests/Milestone.lean#L48-L63) is a hand composition through a query-specific translation theorem. A new query cannot inherit it just by calling `add`. Generate compositional lemmas under a scope context for each recursion unit, including a hypothesis on its continuation. Instantiate them at the empty context for closed queries. Offer an explicit command that fails the build when a named query loses a required proof.

The [e2b/e2c comparison](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/Cleap/Tests/Combinations.lean#L89-L99) is compelling evidence for changing proof generation. The same program gains an iterative interface when the heartbeat allowance is raised. Use the case tree to select the congruence lemma at each call or guard and compose the child proofs. Keep a separate deliberately unsupported fixture for the diagnostic. Once both examples work at default settings, CI should welcome that improvement. A timeout is a poor permanent specification of an API.

### Rigid calls and the trust boundary

Keep the explicit tiers. [RK3](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/Cleap/Tests/Rigid.lean#L66-L91) shows why. At fuel 3 both versions find the three solutions, but only the narrowing version exhausts the search. Replacing a tier can also change positive answers when an ignored argument fails. Record the transitively used rigid callees in query diagnostics.

Two refinements to the report matter here.

1. “A tier 2 call on a free variable is never exhaustive” is too broad. A demanded unconstrained Peano input leaves arbitrarily deep successors. A free Boolean [narrows to two constants](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/KicsLean/Rigid.lean#L53-L67), so a rigid Boolean identity with enough fuel and budget can finish. Add this positive control alongside C5f. Also distinguish the finite profiles tested from a theorem quantified over all fuel.
2. [rebuiltMismatch](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/Cleap/Meta/Lift.lean#L237-L261) models elaboration with fresh metavariables, type constraints and instance synthesis. [Emission](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/Cleap/Meta/Lift.lean#L519-L550) still names the callee and lets Lean elaborate it. The new tests catch important silent substitutions. For a stronger invariant, emit the checked closed specialization explicitly or compare the actual elaborated callee spine with the source. Apply the same principle to generated `Embed` arguments, where [instance priority](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/Cleap/Meta/Connect.lean#L221-L231) currently selects the representation.

The audit change deserves its own decision. [collectAxiomsUpTo](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/Cleap/Meta/Audit.lean#L45-L102) stops at any name recorded as a rigid callee **before** inspecting its declaration. The same walk supplies rule P for proofs. The exception is by name across the environment, so recording a rigid call elsewhere can change the audit of an existing dependency path. This affects the meaning of the audit counts. It does not change Lean's kernel or invalidate the pinned milestone theorems.

Allow ordinary recursion inside opaque user computations for the structural check. Run a separate transitive axiom check with the permitted proof axioms on the entire dependency graph, including rigid callees. Keep the stricter zero-axiom check for generated computation up to that boundary. Test an allowed `Nat.gcd` wrapper and an isolated fixture with a disallowed axiom behind a rigid wrapper. Audit the latter both before and after registering an unrelated call to the same name. Neither registration nor import order should turn a failed proof audit into a pass.

## 5. Sharing, surface syntax and numbers

[SearchDiff](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/Cleap/Tests/SearchDiff.lean#L25-L44) compares multisets with both the enumerator and explicit expected values. This catches multiplicity changes that sets hide. Both evaluators consume the same generated term, and collapsing a value discards its residual map. For open results, compare **relations under one valuation**. Two projections can each have all naturals as instances while the pair represents only the diagonal.

[The supply lemmas](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/Cleap/PreludeProofs.lean#L46-L85) prove separation below distinct sites. They cannot tell whether the generator assigned the right sites. The next useful invariant is that evaluating a let-bound expression allocates its private sites once, a captured argument retains those IDs, and distinct invocations of a closure receive disjoint fresh sites for its body. Prove this first for a closure containing both a captured free variable and a fresh local choice. Check two invocations for the same captured value and independent local choices. This would make progress on Q12 without requiring a complete source semantics.

Keep #32's [operator coexistence test](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/Cleap/Tests/Operators.lean#L16-L34) as a Lean upgrade check. [The parser](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/Cleap/Meta/Surface.lean#L95-L128) inspects modifier syntax by position. Include a doc comment, multiple attributes and a malformed logic declaration followed by a normal declaration using the other library's operators. That exercises error recovery as well as successful parsing.

For D9, preserve the meaning of Lean literals. Peano shape alone says nothing about a user's `OfNat T k`. A legal instance can return zero for every literal. Translating `2` directly to two successors would repeat the implicit-argument problem from #34. Embed the actual resolved closed value or require a proved canonical numeral law. Test a deliberately noncanonical instance. RK1 currently demonstrates `gcdN` on converted Peano arguments. It gives no direct evidence for a native `Nat` surface connection.

A compact literal node is a reasonable optimization after that. If both a literal and a successor chain denote the same number, prove that matching, equality and probing respect that equivalence. In particular, [decode_inj](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/KicsLean/Equality.lean#L243-L257) currently supports the typed unification proof. Preserve a canonical ground encoding, or replace that argument before allowing two ground encodings of the same number. Linear constraint solving is a separate change to the meaning of residual answers.

## 6. Recommended next milestone

I would ask for these in order, keeping the first two on the existing Peano connection.

1. **One open answer, infinitely many instances.** Generate the query below. Prove that a concrete bounded run is exhaustive, that it reports exactly one answer with a residual hole, and that its covered values are exactly the positive Peano numbers. Prove both directions for arbitrary values, with a coherent map-satisfying valuation. An enumerated prefix cannot pass.

   ```lean
   @[logic] def positive : N :=
     let x : N := free
     let y : N := free
     (x =:= N.succ y) &> x
   ```

2. **A negative control that needs the constraint.** Change the operand to `N.succ x`. Prove exhaustive emptiness by the occurs check and the absence of a finite solution. Check a deliberately insufficient node budget separately. Keep [selfUnify_illTyped](https://github.com/trbarbour/cleap/blob/572b02bcac89836a23052029048bcfa811a36751/KicsLean/Equality.lean#L531-L538) as a reminder that success under an arbitrary coherent valuation does not imply typed witnesses for every hidden variable.
3. **A joint answer.** Return `(x, y)` from the first query and prove the instance relation `a = succ b`. Returning `(x, z)` with fresh `z` must instead give every positive first coordinate paired with every natural. The two versions have identical coordinate projections. Only the joint theorem catches a loss of sharing. Require the incompatible alias test from section 2 and a proof of model existence for each emitted map.

If these pass, the project will have evidence for the feature that most distinguishes a logic language from a bounded generator of ground values. One finite result can describe an infinite relation while preserving the dependencies between its variables.
