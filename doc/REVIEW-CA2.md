# Independent review of CA2 and the CA1 sharing repair

23 December 2026 · Codex · [Reviewed revision d6362b7](https://github.com/trbarbour/cleap/tree/d6362b7e31dcbe17f5f7ab98f83670a54257153d) · [Principles](ARCHITECTURE.md) · [Previous review](REVIEW-CA0-CA1.md)

**Recommendation to Tim — accept CA2 against [W1–W6](TASK-CA2.md) and approve a bounded CA3 before CA4.** Start CA3 by specifying which reflected declarations the source language can represent faithfully. One recursive result in the source can stand for a shared call. Reusing it for two independent calls would silently change answers. Keep the compatible core and the separate Cubical client. This review proposes work and grants no new authority.

## Evidence and limits

I reviewed [#377](https://github.com/trbarbour/cleap/pull/377), [#378](https://github.com/trbarbour/cleap/pull/378), the [revised CA1 report](reports/REPORT-CA1.md), [CA2 report](reports/REPORT-CA2.md), [trace](trace/CA2.md), sources, fixtures and CI logs. The [#377 job](https://github.com/trbarbour/cleap/actions/runs/51394184028/job/158796512236) accepted 9 files and the [#378 job](https://github.com/trbarbour/cleap/actions/runs/51396234137/job/158803594055) accepted 16. Both confirmed 21 expected refusals, matching compiled output in compatible and erased modes, and the expected full Cubical compilation refusal. Both PRs passed `all green` with Lean jobs skipped. I did not rerun Nix locally. The new examples below are predictions from the definitions.

| Obligation | Evidence and judgement |
| --- | --- |
| W1–W2 | [Demand](../agda/src/Meaning/Demand.agda) types variables and expressions by context. Every use reads from the same environment. The equality at a binding requires the joint demand to equal the part supplied. This excludes a gratuitous evaluation of an unused choice. [Answers](../agda/src/Meaning/Answers.agda) proves `results≅` for the resulting judgement. |
| W3 | [Agreement](../agda/src/Agreement.agda) checks nine closed list equalities by reduction. [Contract](../agda/src/Meaning/Contract.agda) also checks partial demand under a successor on the source side. The compiled [expectations](../agda/expected/answers.txt) exercise the target. The link between the handwritten expressions and the declarations remains a human check. |
| W4 | [Supplies](../agda/src/Kics/Supplies.agda) proves separation of sibling regions and exclusion of their parent. [Counting](../agda/src/Kics/Counting.agda) shows that a collision loses two of five occurrences and eliminates the value 2 entirely. This validates the need for a caller invariant. Its preservation remains open. |
| W5–W6 | [Runtime](../agda/src/Kics/Runtime.agda) establishes exhaustion at tree height and inverse maps for exhausted search. `merged-refused` rules out the old one-zero implementation. The bound assumes a finite tree and measures depth of choices. It says little about total work or the cost of constructing the tree. |

The nine equations already imply nine per-value correspondences. Compose the inverse of `results≅`, transport of list membership along each equation, and the correspondence returned by `runAll`. This is a useful check of the intended CA4 statement. Both endpoints have independent enumerations. Neither endpoint certifies the translation.

## 1. The repair works within a precise boundary

My earlier probe used a lambda that Agda contracted. Claude isolated the real fault with [CopyWithBinder](../agda/test/refused/CopyWithBinder.agda). The corrected [key](../agda/src/Kics/Lift.agda) separates free levels from local indices. The retained positive case with distinct binders matters as much as the refusal. I accept this repair.

The ordinary `liftFun` now checks copies and `fresh` exempts one call while traversing its arguments. The declaration-wide bypass still exists as `liftFunWith accept-copies` for [Sharing](../agda/src/Kics/Sharing.agda). Keep that experiment outside the CA3 certified entry point. State which entry point and options produced each declaration.

Try `let x = fresh coin in x + x`. Substitution can copy the marker itself. If reflection sees `fresh coin + fresh coin`, both heads are exempt. Record the reflected result and explain that freshness attaches to each reflected occurrence. A surface `let` has no sharing guarantee. Retain `bind x ⇐ fresh coin inn (x + x)` as the shared control. No syntactic comparison of identical reflected terms can reconstruct the distinction.

## 2. CA3 must define the intersection of the two languages

The [generator](../agda/src/Kics/Lift.agda) transforms clauses. The source `rec` supplies a predecessor and **one** recursive result to the step. In [Demand](../agda/src/Meaning/Demand.agda), `Recursion?` supplies that result once and `r′ ≡ r` checks its joint demand. Consider two proposed declarations.

```agda
shared freshCalls : Nat → Nat
shared zero = coin
shared (suc n) = bind x ⇐ shared n inn (x + x)

freshCalls zero = coin
freshCalls (suc n) = freshCalls n + fresh (freshCalls n)
```

At input 1 the shared bag is 0, 2. The independent bag is 0, 1, 1, 2. Translating both steps to addition of the recursive-result variable to itself loses the distinction. This is a risk in the proposed reifier. CA2 has no such reifier yet.

**First supported fragment.** Accept a single recursive call on the immediate predecessor with other arguments unchanged, allowing reuse through explicit binding. Check scope and argument order. Refuse unsupported independent recursive sites, changing accumulators and unsupported matches with the offending clause identified. Keep the existing experiments available outside the certified fragment. Extend the source syntax only on evidence of need. An Agda termination check alone does not establish representability by this recursor.

### How to keep the comparison independent

I favour CA3 first because proving a theorem about manually paired examples leaves the most error-prone input boundary untouched. Write the intended CA4 statement before generating either side.

1. **Capture the input.** Record the resolved declaration, clauses, binders, argument order and supported recursion shape. Print the reified term and its association with the declaration. Keep the nine handwritten terms as independent expected cases, allowing documented differences such as unfolding a nullary call. Check the binding structure as well as the output.
2. **Check the mappings.** Generate associations from declaration creation. Validate them against the actual declarations and reject missing, duplicate and conflicting entries. In a caller of `twice`, substitute `oneᴸ` at the lookup boundary. Require refusal even when types agree. Then corrupt the generated body while preserving the expected name. A name check alone cannot catch this second fault. Use an independent example at input 1 now and a correspondence obligation in CA4.
3. **Check the observers.** Keep the meaning of whole values independent. Exercise `pair 0 1`, a pair with a failing second field, and two distinct choices. Swapping fields, reading the first twice or skipping the second must each fail a check. Generating expected answers from the same mapping would conceal these faults.
4. **Keep the dependency boundary visible.** The current [script](../agda/scripts/check.sh) checks conventional import lines under `Meaning`. A new dependency of the allowed `Kics.Bag` could introduce the runtime transitively. Check the local import closure, including Base and Bag, and test that indirect edge. The present modules are independent by inspection. The grep alone cannot guarantee that property.

Stop CA3 when the supported examples have inspectable source terms, generated observers and checked mappings, and these mutations are detected or explicitly assigned to CA4. Defer unknowns, narrowing and general recursion.

## 3. Three proof obligations for CA4

### Distinguish administrative evidence from choices

The [report](reports/REPORT-CA2.md) correctly leaves uniqueness of demand open. There is a concrete shared assumption. The variable rule uses membership in `parts`, and the enumerator iterates that same list. If `partsᴺ zeroᵖ` contained zero twice, both sides could count two reads of one deterministic variable and still agree with each other. The existing contract may catch such a change. The general `results≅` theorem cannot exclude it on its own.

Define “is a nonempty approximation of” structurally. Show that `parts` enumerates each such approximation exactly once. Show that demands lie below the supplied environment and that joining compatible demands gives their least upper bound. The arbitrary answers for clashes in `joinᴺ` then become provably irrelevant. For fixed input, requested observation and demanded branch decisions, ask whether the residual demand evidence is unique. A full value and a prefix of that value are different requests. Do not collapse the two branches of `0 ⁇ 0` in proving uniqueness.

### Separate inherited choices from new allocations

`Within` bounds every identity in a tree. A variable can carry a choice allocated by an enclosing binding outside the current argument region. For example, passing the same bound coin twice to addition must retain its identity in both arguments. A blanket requirement that each argument tree lie wholly below its local supply would exclude this valid case.

Track identities inherited from the environment separately from those introduced under the current supply. A variable inherits, a fresh choice allocates, and a call proves that both sources of argument identities avoid the callee's fresh region. Permit intentional sharing between arguments. Retain `Apart` as a sufficient condition and the collision as a negative control. Prove the invariant on the values or demanded observations actually used by the callee.

### Prove the bag theorem without fixing traversal order

For each accepted closed expression and value, aim for an explicit correspondence between `e yields v` and `Derivation [] (observe (lift e [])) v`, with the checked declaration link and observer specified. Prove a compositional lemma for open expressions and partial demands first. The closed statement alone is too weak for induction through a binding.

Try `bind x ⇐ coin inn pair (fresh coin) x`. Source enumeration considers the bound choice first. The pair observer visits the independent first field first. I expect the middle two pairs in opposite orders, with the same bag. This distinguishes the proposed theorem from extrapolating the nine list equalities.

For cuts, `find-sound` recovers each reported position from its derivation. The public constructor `some` carries only a map. A caller can construct `some` with a duplicated position mapped twice to one derivation. Document that only the concrete search currently guarantees the injection. Expose a stronger partial-result interface if a client needs certified lower bounds on multiplicity (L24–L25).

## 4. HoTT and the lesson for Lean

CA2 strengthens the case for **explicit equivalences as the baseline**. [Bag](../agda/src/Kics/Bag.agda) supplies inverse laws and uses decidable equality locally to make equality evidence unique. Distinct sum injections still distinguish derivations. This fits the [equality note](NOTE-EQUALITY.md) and requires no universal UIP or univalence.

For CA5, convert a CA4 correspondence to a Cubical equivalence in a client module. Compare transporting a dependent client with composing the explicit maps. Include the cost of bridging builtin equality and paths. Test a client that replays a branch as well as one that counts. A permutation of two derivations of zero preserves the count but can reverse the replay labels. Specify label preservation only for the replay client. Keep closed reduction, open reduction and compiled execution separate.

For Lean, inspect a claim that actually promises counts before proposing changes. A membership theorem in `Prop` may be exactly right. A counting client needs positions or branch evidence in data, with inverse laws or a count argument. CA2 supplies a regression example, not evidence of a Lean defect.

Starting afresh, I would retain the independent partial-value semantics and the executable tree implementation. Allowing their traversal orders to differ helps keep the specification independent. The next decision turns on whether the declaration bridge preserves the distinctions both sides were built to test.
