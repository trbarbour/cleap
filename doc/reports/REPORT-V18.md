# Report: step V18 (a validator guided by the emitted record)

20 December 2026 · brief: `doc/TASK-V18.md` · design: `doc/DESIGN.md` Q25 · code: `Cleap/Bridge/Regions.lean` (section "Step V18"), `Cleap/Meta/CaseTree.lean` (`LiftSummary.consumers`, `RecordKey`, `recordKeyExt`), `Cleap/Meta/Lift.lean` (consumers and keys written by `liftGroup`), `Cleap/Meta/PairTarget.lean` (section `RecordValidate`; the parallel run in `recToRefS`; `#logic_summary` emits `u.lam<i>.fn`) · tests: `Cleap/Bridge/V18Tests.lean`; fixtures `Cleap/Bridge/V18KeyBase.lean`, `Cleap/Bridge/V18KeyForge.lean` · trace: TRACE V18 (`doc/trace/V18.md`)

**Status: V18.1 to V18.4 complete. E1 is proved in general; E2 holds for V16's and V17's emitted lambdas. No production verdict changed; no statement of V13 to V17 was weakened; every new theorem depends on at most `[propext, Quot.sound]`.** The only outputs of earlier steps that moved are the `#logic_summary` pins of V10Tests (five) and E5Registration (one), which now also list `u.lam0.fn`.

## Three findings for Tim

1. **The validator accepts two levels that production refuses.** `lamRec.G` (a recursive call inside a lambda handed to `twiceF.L`) and `List.filter.G` (a recursive call inside a closure handed to its own matcher `List.filter.M1.L`). Production refuses both by V13's G3: "inlining may copy it". The validator accepts because each lambda takes its own supply (it is rebased, V16), so a copy gets a fresh supply; and a generated matcher runs at most one closure per path, which the lifter now records (`LiftSummary.consumers`). Production's verdict stands. Retiring G3 for these shapes would need a semantic theorem connecting a rebased lambda's copies to fresh regions; that is outside this step.
2. **R3 is half met.** The four refusals hold by the validator alone (T1). The other half fails on one shape: a site handed to a function value with no name (`List.foldl`, `RegressFuns.foldl`, `Admissible.apps`). Production accepts these, but the lifter emits no summary for them (V16.3), so the validator has no record. Section 2 lists what is missing.
3. **A name plus a hash is a cheap, sufficient key, and the hash is not the real link.** The hash only detects staleness; the body read against the record is what links the body to the record. The run over every lift in the tree (480 keyed bodies, validator and production checks both) took 1.3 s in total.

## 1. Theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| V18.1 | Done | `Occ` (scope, path, kind, fault), `Record` (the unit's summary and each lambda's), `occsAt`, `validateChecks`, `validate` (`Cleap/Bridge/Regions.lean`). The reader `readBody` (`Cleap/Meta/PairTarget.lean`) visits each occurrence once, before inlining: its literal base and digit (a non-literal digit is a fault, so a digit alias is refused), its receiver, the enclosing unit or lambda (a scope), and the consumer of any function value around it (R1) |
| E1 | Done, in general | `validate_sound`: if `validate r occs = none`, then no occurrence has a fault, every occurrence's scope is one of the record's, and for every scope the record's uses and the body's are `SameHistory` (V17's renaming, empty origins) and both pass the identity check. Axioms `[propext, Quot.sound]` |
| T1 | Done | `against` evaluations: `addTwo`, `addC`, `addD` accepted against their own records (and `addC`'s body against `addTwo`'s record, R6); `mutTwo` (one use too many), `mutConst` (a function value handed to `dup`, not modelled), `mutDigit` (a digit alias), `mutSwap` (allocation and level swapped) and `mutCallee` (receiver swapped to `addC.L`) refused, each with its reason |
| V18.2, R2 | Done | `parallelReport` runs in `recToRefS` on every lift before production's `sharedRecSupply`; on disagreement it logs both verdicts as information; production's verdict decides. `productionVerdict` runs `recCallFault` and `sharedRecSupply` |
| T2 | Done | `#record_parallel M` pins the disagreements of each module that has one (six modules); `#record_parallel_rest` checks that every other module with records has none, so a new disagreement anywhere fails there. A module without a disagreement has no pin, so adding one moves nothing (integration rules: no checked-in fact about the whole tree). Section 2 lists the disagreements |
| V18.3, R5, R6 | Done | `RecordKey` (lift, unit, module, hash of the declaration's value) in `recordKeyExt`, which keeps every module's entries (unlike `liftSummaryExt`, where the last import wins). `findRecordIn`: no key, unavailable (R4); two or more keys, refused, naming the modules; one key with another hash, refused as stale. No lookup goes by history |
| T3 | Done | `addTwo.G`'s key with the hash changed is refused as stale; the real key is found |
| T4 | Done | `V18KeyBase` (the lifter) and `V18KeyForge` (a second writer) both key `keyed.G`; imported together, refused. `#e8_rollback` on `elabLogicDef`: the injected failure leaves no declaration and no extension entry (record keys included); the retry succeeds. The lifter wrote exactly one key |
| V18.4, R7, R8 | Done | `#logic_summary` reads each lambda of the unit's current body, closes it over its free variables (captured data become parameters before the supply) and emits it as `u.lam<i>.fn` (`addLamFn`: the stored value is checked to be the value read). `lamTie u i` re-reads the body on consumption and compares syntactically, not by definitional equality |
| E2 | Done, for V16's and V17's lambdas | `lamTie` true for `useTwice`, `usePartial`, `lamRec`, `lamCoins`, `useShared`; `emittedHistory` (the walker) finds each record's history on the emitted `fn`; the emitted lambdas are V17's hand-written copies up to binder names (`Expr.eqv`). V15's closures were written by hand as tables, not lifted, so there is no emitted lambda to tie |
| T5 | Done | `useShared.lam0.fn : Nat → (c : N.L) → (s : Supply) → (y : N.L) → N.L`: the captured `c` is a parameter apart from the supply. `v18_t5`: bound by its recorded mode in `twiceF`, two delegations at `[0]` and `[1]` (two supplies); one allocation in `useShared`'s record (one datum) |
| T6 | Done | `v17_t5_nested` and `sameHistory_of_sameUses` restated unchanged |
| Registration | Done | `#logic_summary` now emits `u.lam<i>.fn`: E5Registration's pins list it, and its rollback fixture covers it |
| Criteria | Done | `lake build`, `lake exe inventory`, `lake exe coverage`, `scripts/test-checks.sh`, `scripts/check-trace.sh` pass |

## 2. T2: the disagreements and what each means

At the time of writing (counted once, not pinned): 480 keyed bodies (`keyed.G` counted once per writer), 29 levels; the validator accepts 429, refuses 6, has no record for 45. A body with no record is a unit for which the lifter wrote a key but emitted no summary (V16.3); for a body with no level the production checks do not apply.

| Body | Validator | Production | Meaning |
| --- | --- | --- | --- |
| `V10Tests.lamRec.G` | accepts | refuses (G3) | The recursive call sits in a rebased lambda handed to `twiceF.L`. Each application has its own supply, so copies by inlining do not share one. Finding 1 |
| `List.filter.G` | accepts | refuses (G3) | The closure goes to the generated matcher `List.filter.M1.L`, which runs at most one closure per path. The validator trusts the lifter's record of its consumers. Finding 1 |
| `List.foldl.G`, `RegressFuns.foldl.G`, `Admissible.apps.G` | no record | accepts | A site handed to a function value with no name: no summary is emitted, so the validator cannot decide. R3's missing case |
| `V18KeyBase.keyed.G` | refuses | accepts | The T4 fixture: two keys under one name. Intended |
| `Admissible.queryChoice.L` (no level) | refuses | n/a | A lambda stored in a list (`List.L.cons`): data, whose calls are not modelled. No route consumes it now |

All other validator refusals are at levels where production also refuses (`Review`, `Shapes`).

## 3. What R3 still lacks

1. **Summaries for unnamed function values.** The lifter must record, for a site handed to a let-bound function, a call's result or a choice between functions, which function receives it, or emit a summary that names the value's own lambdas. Until then three accepted shapes have no record.
2. **A semantic justification for the two extra acceptances.** Before G3 can be retired, the walker's regions for a rebased lambda inlined twice must be shown fresh, and the matcher's at-most-once property must be a checked fact, not only recorded by the lifter.
3. **Hand-written levels** stay on their own route (R4) and are not counted.

## 4. The cost of R5's verification

- The hash is Lean's structural `Expr.hash`, cached in every expression, so reading it is constant time. It is 64 bits and not cryptographic: two different bodies could collide. It is therefore only a staleness detector.
- The link is the validator itself: it reads the current body and matches it against the record, occurrence by occurrence. A collision would still have to pass that match.
- Measured: validating all 480 keyed bodies, with production's checks beside them, takes about 1.3 s of elaboration in one environment. The parallel run in `recToRefS` adds one body read per lift.

## 5. Choices made (small and reversible)

- **The consumers are recorded by the lifter** (`LiftSummary.consumers`: closure matchers `f.M<k>` and flattened auxiliaries `f.A<k>`), not inferred from names.
- **The context policy is in the reader, not per occurrence in the record.** A function value handed to a consumer that is neither modelled nor recorded makes its uses faults.
- **Separate key extension.** `liftSummaryExt` is last-import-wins; keys need every writer, so `recordKeyExt` keeps them all.
- **Forged keys in T3 and T4.** A Lean environment cannot change a declaration's body or hold two declarations of one name, so a stale record and a second record are written by hand: an altered hash (T3), and a second module that only writes a key (T4). Two legitimate lifts of one name in two modules collide at import before any record is read.
- **The parallel run reports only disagreements**, as information, so no existing pin moved.

## 6. Fixes after the review of PR 254

Codex found four ways the first reader was too lenient or misnumbered; each is fixed and tested.

- **A closed supply.** An allocation, a sub-supply or a supply argument not built from a scope's supply by literal sites (`idAt 0 []`, or a lambda group's outer supply) is now refused. Before, it was skipped. Mutant `mutClosed` (V18Tests).
- **A call at the whole supply.** A call of the level or a continuation at the unit's own whole supply is a use at `[]`, which no record holds, so it is refused, except inside an administrative match alternative, which the reader checks as a whole and skips (`adminAlt`, after Astra's review of PR 254, §5). The match must be on one of the declaration's own arguments; the alternative's whole body must be exactly `NonDet.choice i ars (fun j => D … (v j) …)`, `NonDet.guard g c (D … v …)` or the registered narrowing applied to `k s y…`, with `D … _ …` the declaration applied to its own arguments with only the scrutinee replaced by a pattern variable, and no other argument mentioning the supply. No head name grants the permission anywhere else. Tests: the hand-written `handTwo` (accepted), and `mutWhole`, `mutFakeNarrow`, `mutGuardIn` (a guard in an ordinary branch), `mutNestedBind`, `mutSibling`, `mutChangedArg`, `mutNarrowArg` (all refused).
- **A lambda of several arguments.** `fun x y => …` is one recorded lambda with a supply before each argument; the reader now reads the group as one scope, at its last supply (`readGroup`). Fixture `V18Lams.useTwoArg`.
- **Lambda numbering in a partial application.** The lifter now numbers the closure of an under-applied call after lifting its arguments (`freshLam` inside `partialApp`'s callback), the order in which the lifted term binds and the reader reads them. `#logic_summary` also checks, before emitting, that each lambda read is its record's (the validator's scope check), so the association is checked, not assumed. Fixture `V18Lams.useComposed`.

A second review round found two more:

- **A supply detected through its type.** `Supply` abbreviates `List Nat`, so a closed `[]` handed where a supply is expected was not seen as a supply. An argument is now a supply when the callee's binder there is declared `Supply` (`isSupplyArg`). Mutant `mutNil`.
- **Every under-applied closure is a lambda.** `partialApp` now records the closure it builds whatever it calls (a lifted function, a constructor, a rigid function), with an empty summary when it has no use of its own. Before, constructor and rigid closures had no record, which shifted the numbering. Fixture `V18Lams.useCtorClosure`.

A third round (Codex on the forwarding repair, and I6's test matrix):

- **The matrix of I6 T4.** For each of guard, choice and the registered narrowing: inside an ordinary branch, under a nested binding, beside a sibling call, with a changed forwarded argument. All twelve refused (`mutGuardIn`, `mutChoiceIn`, `mutNarrowIn`, `mutNestedBind`, `mutGuardBind`, `mutNarrowBind`, `mutSibling`, `mutChoiceSibling`, `mutNarrowSibling`, `mutChangedArg`, `mutGuardArg`, `mutNarrowArg`); the real alternatives accepted (`handTwo`).
- **A wrapper's other arguments.** An administrative alternative's wrapper arguments beside the forwarded term must be the alternative's pattern variables, the declaration's own arguments, or types and instances free of supply operations (`inertArg`). Mutant `mutAdminAlloc` (a closed allocation as the choice's identifier).
- **A returned lambda.** A lifted lambda's enclosing scopes are crossed wherever the lambda goes, also when it is returned. An equation that folds a returned lambda into its binders (a second supply binder) is unfolded back into the lambda. Fixture `V18Lams.retShared` (accepted); mutant `retMut` (the allocation moved inside the returned lambda, at the captured supply) refused.
- **The entry match only.** Administrative alternatives are recognised only in the match that is the whole right side of the unfolding equation, the invocation's entry; a nested match, even on a declaration argument, is read like any term (`ReadCtx.entry`). Test: `handTwo`'s body with its match moved under `id` is refused.
- **Exact consumer identity.** A recorded consumer is the generated unit's own `.L` or `.G`, not any name under its namespace.

No T2 pin moved, and no production verdict changed.

## 7. Proposals

- P1. Extend V16.3's emission to unnamed function values (section 3, item 1), then rerun T2.
- P2. Prove the region freshness of a rebased lambda's copies (section 3, item 2) and check the matcher's at-most-once property, then consider retiring G3 for those shapes.
