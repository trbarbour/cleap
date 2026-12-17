# CLeaP design review after #96 · Evidence, joint semantics and discovery

17 December 2026 · [Main through #104](https://github.com/trbarbour/cleap/tree/00acd4fee3f7d8728a71716c8244c030abd9f62c) · [PR #102](https://github.com/trbarbour/cleap/pull/102) at [fa99d16](https://github.com/trbarbour/cleap/tree/fa99d16d7a9e86f8bfe9ae4ecea12d7cdd6b818c)

**Hold #102 for a small correction to the evidence audit.** I would merge the semantic changes and the context-origin check. I would first make the audit account for the complete encoding instance and stop treating an unsuccessful evidence read as an empty set of dependencies. Both affect the assurance given to a user under L20. I found no false pairing in the existing examples and no reason to reopen the choice of a separate joint interpretation.

The seven merges reviewed here are #97–101, #103 and #104. #102 remains a separate proposal. Links to its files below pin the reviewed revision.

## 1. What needs to change in #102

### Record the applied encoding instance

[`evidenceOf`](https://github.com/trbarbour/cleap/blob/fa99d16d7a9e86f8bfe9ae4ecea12d7cdd6b818c/Cleap/Meta/Capability.lean#L270-L292) adds only `inst.getAppFn.constName?` for `Faithful`. The last commit correctly addressed precisely this dependency shape for [`CheckedOp`](https://github.com/trbarbour/cleap/blob/fa99d16d7a9e86f8bfe9ae4ecea12d7cdd6b818c/Cleap/Bridge/Extract.lean#L518-L529). The same reasoning applies to the encoding. The declaration of an instance constructor cannot tell us which arguments were supplied at a particular use.

Consider this regression fixture for a fresh two-constructor type. The names below describe the construction, not existing declarations.

1. Define a plain encoding `enc`. Put one of its required laws in a helper class. Supply the helper through a named instance whose proof uses `Classical.choice`, isolated like the existing E1 fixture.
2. Define a constructive instance builder `mkFaithful [h : Laws]`. Its encoding field is definitionally `enc`. Its [law fields](https://github.com/trbarbour/cleap/blob/fa99d16d7a9e86f8bfe9ae4ecea12d7cdd6b818c/Cleap/Bridge/Faithful.lean#L48-L61) use `h`. The builder itself has no dependency on the specific instance `chosenLaws`.
3. State the pairing with `enc` directly, keeping the helper out of the pairing and typing proofs. The registry [compares statements by definitional equality](https://github.com/trbarbour/cleap/blob/fa99d16d7a9e86f8bfe9ae4ecea12d7cdd6b818c/Cleap/Meta/Capability.lean#L294-L308). Projecting the encoding from `mkFaithful chosenLaws` can reduce to precisely `enc`.
4. Check that registration succeeds and that both reports include the classical dependency. Check the pairing theorem separately to establish that the test would catch an omission. Repeat for `sourceRaw`.

This is why walking the pairing theorem is insufficient even though many existing statements mention `Faithful.enc` directly. There are two claims. The theorem proves agreement at an encoding. Registration additionally attests that the selected encoding satisfies the required laws. The second can have strictly more dependencies.

**Minimum fix.** Collect the constants from the entire instantiated `Faithful` expression, including arguments, just as for the reader's selected instances. Reject or explicitly mark evidence that still contains unresolved variables. Apply this to the actual term used to construct the statement. The current direct [Bit instance](https://github.com/trbarbour/cleap/blob/fa99d16d7a9e86f8bfe9ae4ecea12d7cdd6b818c/Cleap/Bridge/Capability.lean#L21-L30) is a useful positive control, but cannot expose this case.

### Keep the evidence from the successful read

[`statementOf`](https://github.com/trbarbour/cleap/blob/fa99d16d7a9e86f8bfe9ae4ecea12d7cdd6b818c/Cleap/Meta/Capability.lean#L235-L252) resolves the encoding and extracts the term. After comparing theorem types, `evidenceOf` resolves the encoding again and calls a separate reader hook. The [default hook](https://github.com/trbarbour/cleap/blob/fa99d16d7a9e86f8bfe9ae4ecea12d7cdd6b818c/Cleap/Meta/Ext.lean#L56-L66) returns an empty array. [`readerChoicesOf`](https://github.com/trbarbour/cleap/blob/fa99d16d7a9e86f8bfe9ae4ecea12d7cdd6b818c/Cleap/Bridge/Extract.lean#L518-L529) also maps a failed second extraction to an empty array. These outcomes look identical to a successful reading that needed no checked operations.

The normal import path installs the hook, and I have no example of the two reads disagreeing in the shipped queries. The problem is the interface's behaviour when evidence cannot be recovered. Successful registration should entail that collection succeeded. Otherwise a missing dependency can make a profile look *more* constructive.

[`ofDeclWith`](https://github.com/trbarbour/cleap/blob/fa99d16d7a9e86f8bfe9ae4ecea12d7cdd6b818c/Cleap/Bridge/Extract.lean#L494-L507) already returns both products. Let the bridge install one operation returning the term and the dependencies together for the resolved declaration. Build the expected statement and evidence in one pass. On extraction error, fail registration with the cause. On missing stored evidence, show an incomplete record or an internal error. The [current fallback to the theorem alone](https://github.com/trbarbour/cleap/blob/fa99d16d7a9e86f8bfe9ae4ecea12d7cdd6b818c/Cleap/Meta/Capability.lean#L517-L524) silently reintroduces the original B1 problem.

**Acceptance test.** Exercise real registration of a checked query and inspect the persisted evidence after import. The [current E2 test](https://github.com/trbarbour/cleap/blob/fa99d16d7a9e86f8bfe9ae4ecea12d7cdd6b818c/Cleap/Tests/CapabilityRecordChecked.lean#L17-L30) calls `evidenceOf` with the placeholder name `thm`. It checks a useful helper but never registers that capability. Add a failure control where the reader cannot supply evidence and a successful control where the reader legitimately returns no instances. No profile should be issued in the failure case.

These two changes are my pre-merge requests. The tests above are proposed controls from static inspection. I would not wait for the entire B1 programme before merging this slice.

## 2. What I would retain and what can follow

**B1.2, context origin.** Recording the lifter's choice at [generation](https://github.com/trbarbour/cleap/blob/fa99d16d7a9e86f8bfe9ae4ecea12d7cdd6b818c/Cleap/Meta/Lift.lean#L1229-L1241) and checking it at [registration](https://github.com/trbarbour/cleap/blob/fa99d16d7a9e86f8bfe9ae4ecea12d7cdd6b818c/Cleap/Meta/Capability.lean#L207-L234) closes the name-only route. The origin of the context and the author of its proof are different questions. Accept a handwritten proof of the fixed typing judgement. Keep R3 deferred. A proof that a term type-checks in some supplied context does not reconstruct which source site allocated each root. A future reconstruction law should connect the context to allocation on reachable paths, including calls and the distinction between data and branch sites.

**B1.4a, meaning.** [`JointSem`](https://github.com/trbarbour/cleap/blob/fa99d16d7a9e86f8bfe9ae4ecea12d7cdd6b818c/KicsLean/Answers.lean#L54-L90) is the strongest change in #102. A new type can acquire a denotation before its search algorithm exists. [`LawfulJoint`](https://github.com/trbarbour/cleap/blob/fa99d16d7a9e86f8bfe9ae4ecea12d7cdd6b818c/KicsLean/AtomGuard.lean#L418-L453) states the obligation when a search implementation is added. The [atom-free agreement theorem](https://github.com/trbarbour/cleap/blob/fa99d16d7a9e86f8bfe9ae4ecea12d7cdd6b818c/KicsLean/SortedAnswers.lean#L33-L52) then justifies choosing the simpler evaluator on that fragment. Keep the law indexed by the actual instances used. When composing a public runner with a registered theorem, require that law for the very interpretation recorded for the query. Merely finding some `JointSem` for the same result type is insufficient.

**R1 is partial.** [`#logic_record`](https://github.com/trbarbour/cleap/blob/fa99d16d7a9e86f8bfe9ae4ecea12d7cdd6b818c/Cleap/Meta/Capability.lean#L505-L524) shows the lifted name, context origin and evidence. It does not display a frozen extracted term, encoding and reading. Its comment about reading those again on demand exceeds the implementation. The PR description also names `readerChoiceExt` where the code uses `readerChoiceHook`. Keep one persistent registration entry containing the statement and the evidence used to construct it. A future import should be able to explain the old decision without repeating instance search. For conservation, keep the transitive audit authoritative. [Recognising a direct application of `SourceLevel.of_raw`](https://github.com/trbarbour/cleap/blob/fa99d16d7a9e86f8bfe9ae4ecea12d7cdd6b818c/Cleap/Meta/Capability.lean#L286-L292) is useful for presentation, but wrappers and local lets can hide that syntactic shape.

**R5 belongs to the query.** Derive a conservative “may post an atom” property transitively across calls. In the absence of a proof of atom freedom, use the joint reading where supported or report the gap. A binding-only theorem can still be labelled explicitly. Use [G1–G3](TASK-B1.md#tests). The demanded **false** atom is the important negative test because both answer sets can be empty while a cut and a refutation have different meanings. The ability to prove an equivalence must never select the interpretation being certified.

**R9 and Q4 need a clarification before implementation.** A guard key can recur on different paths. A single guard can also mention both a dead field and a Boolean operand. The causes need not be logically exclusive. Specify one diagnostic per refusal occurrence, with deterministic priority or a nonempty collection of reasons. Test two branches using the same key and one atom with two bad references. Never coalesce events by key alone. Distinguish conflicting payloads, inaccessible fields and wrong operand types. None warrants trying again with more credit.

## 3. The merged work and the next decisions

### #97–98 · Architecture and dependency cycles

#97's [D40](DESIGN.md#design-debates-and-decisions) makes progress an optional contract of the driver and solver. Keep it. The three briefs also turn previous counterexamples into useful acceptance tests. The [P1 brief](TASK-P1.md#goal-and-scope) records a Lean check of the malformed pair, and [#98](../Cleap/Tests/AuditCycle.lean) pins the cyclic dependency fixture.

[`axiomsWalk`](../Cleap/Meta/Audit.lean#L111-L180) tracks open ancestors. Removing the current root from the returned set permits caching only when no other incomplete ancestor matters. Backtracking in the diagnostic search is necessary because a reachable axiom may require leaving a cycle by another edge. Keep this approach. A full strongly connected component implementation can wait for a measured reason. Update D29 to describe what shipped. The [two-order comparison](../Cleap/Meta/Audit.lean#L595-L614) and unchanged pins support “no change observed in the checked inventory”. They cannot establish that every historical report was correct.

### #99–100 · What discovery now means

**Give the solver an explicit stage or radius.** Keep that input separate from remaining driver fuel. The [reference solver](../KicsLean/RefSolver.lean#L209-L226) splits a column or proposes a point, subject to an optional checked closer. [The staged theorem](../KicsLean/RefSolver.lean#L560-L580) supplies a model once the box contains one and the driver can explore it. [No fixed radius satisfies the original progress law](../KicsLean/RefSolver.lean#L632-L644). A reserved solver column would entangle a scheduling parameter with projection, column identity and model interpretation for no semantic benefit. A box miss is inconclusive. Keep progress and refutation separate.

**The main advance is local discovery without an exhaustive round.** A [joint derivation](../KicsLean/LocalDiscovery.lean#L153-L166) follows valid branches holding under one valuation, ending at a value probe. [Refinement](../KicsLean/LocalDiscovery.lean#L176-L197) preserves the path. [Local discovery](../KicsLean/LocalDiscovery.lean#L285-L296) obtains actual answer membership and a credit path given bounded branching and enough breadth-first nodes. This removes the old circular dependence on having already found the answer.

Two qualifications matter for L19.

- [`witnessed_of_derivation`](../KicsLean/LocalDiscovery.lean#L313-L328) is a **one-round** theorem. It takes an exact store, a model in the chosen box, the path and explicit resource inequalities. It returns a witnessed candidate and branch satisfaction. To claim coverage of a particular ordinary value, carry an instance of the leaf value under that same valuation. The solver's own witness can be different. A theorem from a source observation also needs a bridge to a finite operational derivation.
- [`sib`](../Cleap/Tests/LocalDiscovery.lean#L32-L38) has a literal `.cut` sibling. This proves the intended separation from exhaustion. It does not exercise a sibling whose frontier keeps growing with fuel. Add a refining family with another layer of choice before the cut at every fuel and a stable shallow success on the other side. Check that the witness threshold is independent of the eventual depth of the sibling.

**Close the quantifier gap once, generically.** For a fixed finite path of depth `d`, branching bound `A ≥ 1` and fixed leaf store of width `w`, take radius `j` and exponentially growing credit and nodes with positive bases. Credit must eventually cover

```text
(2 * (2*j + 3)^w + d * slice) * A^d
```

The width and path constants must stay fixed across refinement. With `j` large enough for the model, the remaining obligation is eventual exponential domination of this fixed polynomial. One constructive proof uses the degree-`w+1` binomial term in `2^j` to obtain a computable threshold. Alternatively schedule an explicit diagonal over radius and driver allowance so each fixed radius recurs with unbounded allowance. I prefer the first route for the present schedule. Merely increasing both resources independently is insufficient. For instance, making the radius exponential too can outgrow the sufficient credit bound. Failure to meet that bound alone does not prove failure of search.

### #101 and #103 · Costs, policies and measurement

Use [`reqBack`](../KicsLean/DeliveryPolicy.lean#L146-L175) for a known path and the uniform bound for planning before a path exists. Neither is generally a minimum. Retain `FeePolicy.Capped` as evidence required by the delivery theorem. Leave the wider policy interface available to bounded experiments. Spending everything can be sound for a single round while offering no eventual delivery. Keep the slice default.

[The counter definitions](../KicsLean/Counters.lean#L8-L45) make an important distinction, but “invocations” still invites misreading. One successful entry into the driver can trigger many calls of the solver function. I would document four quantities.

| Quantity | Event or unit |
| --- | --- |
| Attempt | A charged guard check or a leaf check with a log |
| Driver start | Positive fuel and a store successfully built for that check |
| Solver step | An actual call of the store-to-verdict function inside the driver |
| Allocation | Fuel handed to the check, including unused allowance |

`invocations_le_attempts` concerns the first two. A unit of fuel permits a solver step. It does not bound the cost of scanning coefficients, constructing stores, checking certificates or running an arbitrary closer. The [box implementation](../KicsLean/RefSolver.lean#L203-L223) can evaluate bounds repeatedly, so I would remove the report's exact “once per column” language unless instrumented.

[The benchmark](../BenchY4.lean#L64-L82) traces visits and solver steps. The [reported rows](reports/REPORT-K2.md#3-y4-what-a-pruned-parallel-round-evaluates) show no extra visits in the older expression. Keep the explicit shared level in #103. The experiment did not count store builds directly and the worker loop uses a list map. It cannot establish a general allocation or parallel speed result. A useful next benchmark would force several splits per driver start and independently count `exactStore` evaluations. Do this before adding a cache.

### #104 · Composition and sharing

[`letGuard_paired`](../Cleap/Bridge/GuardSupp.lean#L28-L52) is a meaningful test for support, because a let-bound value depends on the roots read by its guard. Keep the distinction between a guard around a computation and an atom inside an operand of the binding unifier. The latter still needs its own joint law.

[`sumChoice_paired`](../Cleap/Bridge/SumChoice.lean#L95-L103) connects the reader and generated code of the same declaration. That resolves the earlier substitution of an inlined copy for the target under review. Defer a general open reader until a parameterised claim needs it. Meanwhile strengthen the observation. [`sumChoice`](../Cleap/Bridge/SumChoice.lean#L31-L35) returns only `x`. For nonnegative `x+y=k`, the possible x values for targets 1 and 2 have union `{0,1,2}`, exactly the set for constant target 2. Dropping the first target would pass a membership test. A discriminating follow-up observes `(k,x)`, or constrains `y=0` and checks that both 1 and 2 survive. This is a limitation of the observation, not a defect in the pairing theorem.

## 4. Two corrections to the P1 brief before coding

1. **Qualify X3 by liveness on both sides.** Give `p` product type and a malformed nullary head. Give its otherwise unconstrained first child and an independent natural root `z` the same numeral 7. The proposed top-down repair replaces the malformed pair by the canonical pair, whose first field is zero, and preserves 7 at `z`. Equality of two same-code IDs has been lost. This is allowed because the child was never in scope. State preservation only for justified paths. Keep term scope separate from typing, then bundle scope and compatibility for search-state preservation. The old flat theorem has a weaker premise and remains useful on its own.
2. **Make C5 a test of the right observable.** The proposed mutant has the same `y` projection by construction. No theorem observing only `y` can reject it on that basis. State the negative pairing against a pair-valued source or a joint relation over both IDs. Also pin C2 carefully. If one aliased parent is opened as a pair, a coherent satisfying assignment gives the other the same pair tree. The original contradictory field demands then have no raw model. Whether the syntactic scope checker admits a field via the alias is a separate question. Test it with consistent fields too.

## Verification and scope

I reviewed all 25 file patches in #102, the B1 brief, the merged PRs' changed-file inventories and discussions, and the relevant implementations, theorem statements and controls. GitHub reported successful CI at all eight reviewed heads. [The #102 build and audit](https://github.com/trbarbour/cleap/actions/runs/50020622456) passed. GitHub reported a clean merge with the main revision above. Its review summary now also records a completed automated review at `fa99d16`. The earlier comment on applied `CheckedOp` instances is addressed there. The analogous `Faithful` issue is distinct.

Lean and Lake were unavailable locally. I did not reproduce CI, rerun the benchmark or mechanise the proposed regressions. The merge judgement concerns the pinned revision. This document does not change #102 or any implementation.
