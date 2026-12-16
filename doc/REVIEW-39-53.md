# CLeaP design review · PRs #39–53

16 December 2026 · [main at 8f01497](https://github.com/trbarbour/cleap/tree/8f01497a57c9b443824f55d6b6beff3d9b088778) · [open #47 at f132a64](https://github.com/trbarbour/cleap/pull/47) · follows [the architecture guide](ARCHITECTURE.md) and [adoption plan](ADOPTION.md)

**Hold #47 for a small semantic revision and integration checks. Keep the checked-precondition feature.** The new design makes a real improvement over Step 3i. There is now a source theory capable of disagreeing with a well-typed translation, and a constructive model for sorted products. The most important remaining risk is the meaning attached to evidence when moving between layers. Three labels warrant particular care.

| Label | What the evidence establishes | What still needs evidence |
| --- | --- | --- |
| Checked `if h` in #47 | The emitted primitive grounds arguments and decides the precondition | Agreement with the demand of the written conditional |
| `confirmed` in #53 | A model of a derived arithmetic store | One valuation satisfying that store, the original map and the answer together |
| `source proved` in #45 | A correspondence theorem for the particular term and encoding supplied to registration | That these are the intended source and observation for this declaration |

I would resolve the first before merging #47 and the second before exposing constrained existence, emptiness or counts. None of the three requires abandoning the verified runtime.

## 1. Pre-merge review of #47

### Integration

GitHub reported the reviewed head as unmergeable. Its [workflow run](https://github.com/trbarbour/cleap/actions/runs/49719803456) succeeded. The merge base is `4009640`, before #53. I compared the branch against current main and ran `git merge-file` on the five paths changed on both sides. The only textual conflict was the end of `KicsLean.lean`. Retain both `import KicsLean.Constrained` and `import KicsLean.Grounding`. The test root, classical-check script, DESIGN and TRACE merged cleanly in that check. Verify that both test families and both module lists remain active, then run [the full checks](CHECKS.md) on the integrated revision. This review does not modify #47.

### What works

Using a proof binder in the true branch gives Lean a legitimate local hypothesis. Constructing a fresh proof on each ground alternative avoids trusting an elaboration placeholder. The restricted last-proof shape, explicit refusals, executable decider checks and tests with nonstandard instances are good choices. Keep the direct proof form. A supplied proof can also exist for an unknown argument, for example a reflexive obligation `x = x`. Opacity prevents assuming arbitrary facts about a choice. It does not restrict all proofs to ground terms.

The [grounding tests](https://github.com/trbarbour/cleap/blob/f132a6460369a937c38a69a3ee117ba5c534237f/Cleap/Tests/Grounding.lean#L27-L77) are especially valuable. A free Boolean can finish. For the Peano identity the theorem quantifies over every fuel and node budget. A budget cut can intervene before the narrowing cut is reached. Keep the theorem at that precision. The same file's `failFirst` and `freeFirst` already demonstrate the issue below.

### Blocking design issue — when does the guard run?

[`liftDite`](https://github.com/trbarbour/cleap/blob/f132a6460369a937c38a69a3ee117ba5c534237f/Cleap/Meta/Lift.lean#L683-L709) recognises the whole conditional, then [`liftRigid`](https://github.com/trbarbour/cleap/blob/f132a6460369a937c38a69a3ee117ba5c534237f/Cleap/Meta/Lift.lean#L608-L653) emits `rigidDec2`. [That combinator](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/KicsLean/Rigid.lean#L220-L224) makes the first argument known, then the second, then decides. This is reasonable for a direct rigid call. It forces arguments used only in the true branch of a conditional even when the guard can already refute it.

Use the declarations from [Precondition.lean](https://github.com/trbarbour/cleap/blob/f132a6460369a937c38a69a3ee117ba5c534237f/Cleap/Tests/Precondition.lean#L30-L46). This is a proposed regression, derived by unfolding the definitions.

```lean
@[logic] def zeroDivisor : N :=
  let a : N := free
  let b := zero
  if h : 0 < toNat b then divP a b h else failed
```

* A condition-first reading checks the ground zero, takes `failed` and never inspects `a`. With adequate nodes it returns exhaustive emptiness even at fuel zero.
* The emitted call first runs [`known 0` on the free Peano numerator](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/KicsLean/Rigid.lean#L80-L93). Its narrowing alternatives cut before the test. Increasing fuel admits finitely many numerators that fail, leaving the deeper successor path open. A small node budget can intervene first.

The ground solution set is empty either way. The ability to establish emptiness changes. A future capsule may have to return undecided indefinitely. D20's strictness applies once the rigid call is entered. It does not by itself specify that a source conditional enters a call in an unselected arm. [`dCoin_generic`](https://github.com/trbarbour/cleap/blob/f132a6460369a937c38a69a3ee117ba5c534237f/Cleap/Tests/Precondition.lean#L157-L170) proves by reflexivity the expansion with both `known` calls outside the test. Its numerator is already ground. It cannot distinguish these readings.

**Preferred repair.** Preserve condition-first demand for Lean's `if h`. For the supported shapes, ground the locals required by the predicate once, decide it, and on success ground any remaining call arguments with the shared decisions intact. If that translation is too large for this PR, restrict the accepted syntax to cases where the demanded arguments and order are justified. Retain direct `rigidDec2` for the explicitly strict call. Another defensible policy is a separately named strict operation with its own demand rule. I would avoid giving ordinary `if` this exceptional meaning silently.

### Guard identity also needs a negative control

The [recogniser](https://github.com/trbarbour/cleap/blob/f132a6460369a937c38a69a3ee117ba5c534237f/Cleap/Meta/Lift.lean#L613-L627) compares the proposition and decider by Lean definitional equality. It checks that the **callee's** mentioned arguments are locals. It does not independently establish that computing the written condition has the same demands. Consider this additional test in the same namespace.

```lean
def keep (b _ignored : N) : N := b

@[logic] def hiddenDemand : N :=
  let b := two
  if h : 0 < toNat (keep b failed) then predP b h else failed
```

Plain Lean can unfold `keep b failed` to `b`. A tier 2 call of `keep` in logic code must also demand its failing argument. If accepted through conversion alone, replacing the condition with a check on `b` can introduce a positive answer. This distinguishing test still needs a Lean run. Require a targeted refusal or preservation of the failing demand. Match the elaborated predicate application and its argument occurrences before unfolding arbitrary user functions. Permit further conversions only under a demand-preservation rule.

Finally, [`preconditionOf`](https://github.com/trbarbour/cleap/blob/f132a6460369a937c38a69a3ee117ba5c534237f/Cleap/Meta/Lift.lean#L272-L304) checks a synthesised decider, and emission names the callee again. D31's longer-term goal of emitting the checked specialisation or validating the actual elaborated application remains worthwhile. Keep this separate from the demand fix. Test a nondefault decider and inspect the generated term, including its embedding.

**Merge criterion.** Resolve the imports, settle and document K8′, pin the two cases above plus a shared successful control, and obtain green integrated checks. I would then support the restricted feature without waiting for general dependent conditionals or for C1 work.

## 2. The most consequential issue on main — arithmetic confirmation

The [C1 report](reports/REPORT-C1.md) correctly limits K12. I would raise its priority. There is a concrete obstruction to proving the unrestricted converse from the current store. The missing information has already been discarded.

Take [R1's `positive.R.search 1`](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/Cleap/Tests/OpenAnswer.lean#L219-L254). It exhausts in two nodes with one residual answer `S(_1)`. The original relation is `x = succ y`. Supply root list `[xId,yId]` and the additional atom `x = 0` to the [C1 bridge](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/KicsLean/Constrained.lean#L215-L233). Use one solver step with the existing [`boxSolver`](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/Cleap/Tests/Constrained.lean#L31-L48).

1. [`numeral`](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/KicsLean/Constrained.lean#L57-L65) returns a fixed number only after seeing the whole chain to zero. The successor here has an open tail. Neither root is a fixed numeral.
2. [`storeOf`](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/KicsLean/Constrained.lean#L109-L132) therefore contains `x = 0`, `x ≥ 0` and `y ≥ 0`. It lacks `x = y + 1`. The vector `[0,0]` passes the arithmetic check.
3. `classify` can return `confirmed [0,0]` and the bridge can leave `undecided` clear. Yet a coherent valuation satisfying the answer map makes `x` a successor. No such valuation satisfies `x = 0`.

This is a static trace through the runtime definitions, ready to pin as a Lean regression. A second test uses an alias `x = y` and the atoms `x = 0, y = 1`. Both examples use distinct, in-range root names. Validating the variable list alone cannot fix them.

**Why the theorems survive.** The translated store is a relaxation. Refuting it safely rules out a concrete solution. Finding a model of it gives only a candidate. [`confirmed_models`](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/KicsLean/Constrained.lean#L295-L324) promises the store property. `CoversC` still asks for a joint valuation, and [`bridge_complete`](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/KicsLean/Constrained.lean#L349-L360) preserves coverage of actual solutions. None makes a nonempty list of these labels a positive existence decision. The issue is directly relevant to L14 and L17.

**Small safe change.** Distinguish `storeModel` from `witnessed`. Whenever the client requires existence, leave a candidate unresolved until it has a checked joint witness. Do not discard a candidate because one proposed model fails to lift. A different model might work. Keep the current certified closure path.

**Durable change.** Compile the relevant natural-number part of the decision graph. Intern canonical IDs, emit equalities for aliases, `u = 0` for zero and `u = v + 1` for a successor with child `v`. Include nonnegativity for fresh internal columns, preserve sharing, validate atom indices and require the advertised Peano sorts. Hide private columns existentially. Prove both directions between feasible assignments and extendible valuations. In the reverse direction build **one** sorted valuation satisfying the original map, the atoms and the returned value. A default [sorted model](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/KicsLean/SortedModel.lean#L177-L218) alone need not satisfy the solver's chosen numbers.

Keep a further distinction between proving one witness and describing all solutions. Retain the residual constraints even after finding a witness. [`CResult.plain`](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/KicsLean/Constrained.lean#L198-L209) is a projection that requires the caller to retain the original variable list and atoms. A public result should carry this context or be indexed by it.

## 3. Which guarantees now compose?

### #39–42 — design, source rules and constructivity

The adoption of L13–L22 in #39 was justified. [The source rules](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/Cleap/Source/Semantics.lean#L39-L67) make one approximate value available to all occurrences of a binding. Different uses can observe different amounts of that same value. Bottom accounts for an ignored failure. [The alternative rules](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/Cleap/Source/Controls.lean#L57-L116) actually distinguish eager binding and textual substitution. This is the independent semantics requested in Q12 for a small fragment. Extend this layer before assigning a general meaning to dependent conditionals.

#41 made the important distinction between a computational dependency walk with local rigid boundaries and [transitive axiom collection](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/Cleap/Meta/Audit.lean#L127-L158). The [exception list](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/Audit/ExceptionData.lean) is empty. #42 includes the source layer in the classical-use checks. Keep the transitive test authoritative and the source scan as a development aid. The claim is scoped to audited declarations. The metaprogram and deliberately negative fixtures have separate roles. The [L13 entry](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/doc/DESIGN.md#L43) still quotes 103 of 1,140 as outstanding. Mark that as historical and link the current audit. Derive any live counts from CI, including an inventory check for new modules.

### #43 and #46 — open results and compatible maps

[`SumTo.answers_iff` and `covers_iff`](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/Cleap/Tests/SumTo.lean#L151-L165) now separate a search-free arithmetic proof from coverage for **any exhaustive** budget. R1's positive, cyclic and starved controls make a credible test of the difference between open success, impossibility and lack of resources. Repeat this pattern for constraints.

R2 addresses the cross-sort alias objection in #37. [`searchAt_compatible` and `searchAt_has_instance_sorted`](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/KicsLean/SortedSearch.lean#L433-L460) make the sort hypothesis explicit, and the latter still needs well-scoped reported maps. The [three product theorems](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/KicsLean/ProductQueries.lean#L198-L259) distinguish succession, independence and equality. They are reference programs. Automatic evidence for a generated query over arbitrary products remains a separate step.

Before connecting generated products, give search a common invariant for scope and sort compatibility preserved by every child, with a theorem for accumulated answers. Before sums, revisit [`Srt.field`](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/KicsLean/Sorts.lean#L49-L61). A child index alone cannot distinguish the first field of `left Nat` from the first field of `right Bool`. Derive the field sort under an established parent decision or make the context path-sensitive. Test aliasing before the parent is decided, after either choice, and after merging already-decided parents. A subsort hierarchy would not resolve that ambiguity.

### #44–45 and #48–50 — validation and generated evidence

The strongest S2 example is the pair-mediated sharing test. An ordinary nested match can substitute an already known constructor and never exercise the second ID lookup. The paired example and mutants in [the S2 report](reports/REPORT-S2.md) test the implementation path that matters. Preserve both. The [source reader](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/Cleap/Bridge/Extract.lean#L226-L243) and the [five independent extraction equalities](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/Cleap/Bridge/ExtractTests.lean#L21-L28) are valuable checks on the particular pairings.

**Close the registration gap.** [`statementOf .source`](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/Cleap/Meta/Capability.lean#L118-L144) fixes the program but leaves the source term and encoding to unification with the theorem. [`SourceLevel`](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/Cleap/Bridge/Capability.lean#L18-L34) checks `∀ b, Obs e (enc b) ↔ answers P b`. Consider a target with both bit answers. Take `e = zero` and encode both bits as zero. Both sides are true for each bit. This is a true statement with a useless encoding. The five existing pairings have separate checks. Future registrations need the same protection.

Fix the source with `source% q` where supported and the observation map with a registered type connection. Require a round trip on total observations or both injectivity and coverage of the intended observations. Else report “paired with supplied specification” and display its term and decoder. Add negative fixtures for a constant encoder and an unrelated source tree with the same answer set. Preserve an explicit route for hand-proved equivalence to an extracted term.

The switch to syntax-directed evidence, compositional goodness and [checked parameter domains](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/Cleap/Meta/Capability.lean#L169-L197) is sound design. It removes a practical dependence on tactic search. Clarify the inventory in two places.

* “For every argument” ranges over embedded source arguments. It does not quantify over arbitrary lifted holes and partial inputs.
* [`exact_of`](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/KicsLean/Capability.lean#L41-L51) needs an exhaustive run and covers values from a threshold onward. Print this qualification. Where [`MonoSem`](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/KicsLean/MonoSem.lean#L22-L77) is available, promote a success to the maximum of its original fuel and the threshold and expose a full membership equivalence. Even this conclusion concerns the target until the source obligation is separately met.

## 4. #51 — fairness and the practical meaning of fuel

[Cost.lean](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/KicsLean/Cost.lean#L38-L125) answers an important architectural question. Ground addition can inspect `a+1` constructors at zero narrowing fuel, whereas a hole denoting `a` needs exactly `a+1` fuel in the proved case. A probe can therefore hide significant work. Keep separate accounting for recursive inspection, search nodes and solver effort.

[`searchFair_discovers`](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/KicsLean/FairDiscovery.lean#L148-L162) starts from a finite derivation with a branching bound through its depth, uniform across fuels. [`answers_discovered`](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/KicsLean/FairDiscovery.lean#L223-L231) additionally uses a round without a node-budget cut at the successful fuel and a uniform branching bound. Preserve those qualifications in any public claim. Q20 should prioritise generating the branching bound and proving termination along a valuation-guided path. A finite successful path is a more local obligation than finishing all its unrelated siblings.

The proof uses stage `n + width A d` as a convenient upper bound. Since [stage budgets double](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/KicsLean/Fair.lean#L79-L91), use the first stage satisfying both inequalities for estimates. A logarithmic stage index is sufficient once the required fuel and width are known. Avoid treating the proof bound as a recommended allocation. Keep the empty schedule internal or return an explicit “no round run” status. A public empty accumulator whose flags say exhaustive is a poor basis for a negative conclusion.

## 5. #52–53 — what to authorise next

Keep the integer-first certificate checker and the exact, restricted [projection theorem](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/KicsLean/Solver.lean#L301-L335). Extend only with matching checker laws. [`solve`](https://github.com/trbarbour/cleap/blob/8f01497a57c9b443824f55d6b6beff3d9b088778/KicsLean/Solver.lean#L65-L73) passes the remaining fuel to **both** split children. This bounds depth. A repeatedly splitting solver can still produce exponentially many leaves. Before placing it in the search loop, enforce D14's intended work accounting explicitly, including how resources are shared or replenished on splits. Add a solver that repeatedly splits a redundant atom and measure calls, live leaves and certificate cost.

### Recommendation on the eight questions in [REVIEW-D23-25](REVIEW-D23-25.md)

| Questions | Decision I would take |
| --- | --- |
| 1, 3 | Keep order unobservable. Start with existential and membership observations under a precise contract. Design an abstract finite bag separately. Require permutation-invariant elimination. For a binary reduction, commutativity alone does not guarantee independence of regrouping. Require associativity as well, or commuting accumulator actions for a sequential fold. |
| 2 | Defer counts even for closed ground programs until the source specifies the events being counted. A ground restriction removes residual variables but leaves demand and sharing unresolved. |
| 4, 5 | Publish a complete collection only after an exhaustive, semantically resolved run. A checked joint witness can establish existence early if that is a separate interface. Never infer presence from a relaxed store model. Prove stability for the actual solver and schedule, since fixed-budget binding-only stability alone cannot establish it. |
| 6 | Require certified projection for links to outer variables, otherwise retain the residual and report undecided. Scope a witness to its outer assignment. |
| 7 | Use deterministic resource allocation and test permutations of worker completion. A deterministic split can still starve a branch. Specify eventual growth if promising fairness. |
| 8 | Allow only rewrites preserving the observations exposed in that context. Retain the counterexamples for dropped correlations and duplicate values. |

**Why question 2 matters now.** In S1, `let x := coin; zero` can use bottom, zero or one as the binding approximation. Even bottom can be derived in several ways. Counting proofs of `Derives` would count irrelevant approximations. Counting target paths would depend on optimisation. I recommend counting distinct **demanded source choice events and their selected arms**, modulo fresh renaming and irrelevant evaluation order, with shared demands counted once per choice. Make this a separate trace semantics and prove that forgetting traces recovers ordinary observations on the supported fragment.

| Closed source example | Proposed total multiplicity |
| --- | --- |
| `zero` | 1 |
| `zero <\|> zero` | 2 |
| `let x := coin; zero` | 1 |
| `let x := coin; (x,x)` | 2 |
| `(coin,coin)` | 4 |

Also test one shared choice demanded twice but returning the same constant in both arms, a choice captured outside the capsule and replay at larger fuel. An outer choice selects a family of inner results. It should not silently multiply the inner count. Until those rules exist, I would authorise work on witness-backed existence and projection while keeping `count` unavailable.

## 6. Order of work and review scope

1. Integrate #47 once its demand contract and regressions are settled.
2. Pin the incompatible arithmetic model in #53 and separate store evidence from joint witnesses before C2.
3. Bind source registration to extraction and a faithful encoding. Extend S1 with typed unknowns and guards. Use `positive` plus `x = 0` as the first cross-layer negative example.
4. Carry the sorted invariant into generated search and develop the bounded-branching evidence. Introduce counts only after the source trace laws.

I reviewed all fifteen PRs after #38 through #53. Fourteen were merged. #47 was open. GitHub showed a successful workflow run at each reviewed PR head. I inspected the merged and proposed sources, proof statements, controls, reports and overlapping file changes. I did not run Lean or Lake locally because the toolchain was unavailable. The merge-file conflict was reproduced locally. The new examples above are deductions and proposed tests. This document changes no code or design decisions.
