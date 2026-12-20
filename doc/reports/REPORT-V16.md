# Report: step V16 (a closure's description emitted with the lift; an allocation traced through instantiation)

20 December 2026 · brief: `doc/TASK-V16.md` · design: `doc/DESIGN.md` Q25, Q24 · code: `Cleap/Bridge/Regions.lean` (section "Step V16"), `Cleap/Meta/CaseTree.lean` (`UseRec`, `SiteRec`, `LiftSummary`, `liftSummaryExt`), `Cleap/Meta/Lift.lean` (recording), `Cleap/Meta/PairTarget.lean` (`#logic_summary`) · tests: `Cleap/Bridge/V10Tests.lean`, section `V16`; registration and rollback fixtures in `Cleap/Bridge/E5Registration.lean` · trace: `doc/TRACE.md` §125

**Status: V16.1 to V16.5 complete; F1 to F3 proved in general or on the fixtures the brief names; F4 (wanted) checked by `decide` on two fixtures.** No statement of step V13 or V15 is weakened: `Use`, `Closure`, `Bindings`, `instUse`, `instantiate` and `instantiateV` are byte-identical, and every V13 and V15 test and pin is unchanged. Axioms are unchanged: every new theorem depends on at most `[propext, Quot.sound]`.

Fable was consulted once, after reading the lifter (ruling of 20 December, no escalation). Its ruling fixed the reading of T2 to T4 below.

## Three findings for Tim

1. **The lifter's function values are rebased closures.** A closure the lifter builds as a value (a lambda, `liftLambda`, or an under-applied call, `partialApp`) takes one supply per application (D27). Applying it at `site n s` hands it a fresh region `[n]`, the way a named callee's call does. It never captures a sub-supply of its caller. The captured kind of brief T2 (V15's `Closure.capture`) occurs only in hand-written levels such as `hoLevel`. So a lifted closure is bound like a named callee: `bindRebased` turns a delegation to the parameter `k` into a delegation to the function `"λk"`. `instantiateR` is `instantiateV` of the result (F1).
2. **Brief test T3 is met by the identity equation, not by conformance, and a theorem says why.** `mutConst_eq_addTwo` proves that `mutConst.L n s x y = addTwo.L n s x y` for every argument. Lean computes the shared recursive result once, so no semantic statement can tell the two apart. In particular conformance to `addTwo`'s description holds for the mutant (`v16_t3_conforms`). What separates them is identity. The lifter records nothing for the hand-written mutant (`#logic_summary mutConst` is refused), and the walker refuses it (V15's T4 pin).
3. **The production refusals are therefore kept (brief T6).** `sharedRecSupply` and `recCallFault` stay unchanged. T4 does not catch both regressions semantically: the exchanged descriptions are caught by conformance (T2), and the partial-application mutant only by identity (T3).

## 1. Theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| V16.1, F1 | Done, in general | `covers_instantiate`: a successful instantiation covers **exactly** what the summary covers (an iff, stronger than the composition asked for); `covers_callee` (a named callee's part); `covers_instantiateR`; `covers_drop_child` (the brief's check) |
| V16.2, F2 | Done, in general | `traceCheck` (Boolean), `traceCheck_of_instantiate` (it holds of every successful instantiation, at every supply), `instantiateV_trace` (F2: every entry of a named callee's validated summary has its rebased image, every entry of a closure's summary its captured image, and each image its owner record in the canonical table) |
| T1 | Done | `v16_t1_coarse`, `v16_t1_precise` (closure, captured paths); `v16_t1_named` (named callee, rebased paths): deleting the child under an intact delegation leaves `Covers` unchanged and fails `traceCheck` |
| V16.3 | Done for named functions, parameter applications and lambdas | The lifter records each use when it allocates the site; `#logic_summary f` emits `u.summary`, `u.origins`, `u.lam<i>.summary` and `u.lam<i>.origins` per unit, recorded in `generatedExt`; a registration fixture and a rollback fixture with an injected failure (`E5Registration`); `#e8_rollback_complete` now counts 18 generators (with those of E9 and R1), in `E9Tests` |
| Rebased closures | Done | `bindRebased`, `instantiateR`; `v16_twice`: `twiceF f x = f (f x)` with `f` rebased gives two images at two regions; as a captured `Closure` it is refused |
| T4 (T4a) | Done | `emittedAgrees`: equal (up to identities) on every lifted body the walker reads; two bodies the walker refuses, explained (F3) |
| T2 | Done | `v16_t2`: two closures with capture `[0]`, descriptions `kDesc 1` and `kDesc 0` exchanged; `instantiateV` and `instTable` accept both, and conformance fails for both (`kRef_not_conforms`) |
| T3 | Done, as a theorem | `mutConst_eq_addTwo`, `v16_t3_conforms`; `#logic_summary mutConst` refused |
| V16.4, F3 | Done | `ConformsRef`; `v16_f3`: V15's `kClosure` body is `kDesc 0` and the callback `kRef 0` conforms to it |
| V16.5, T5 | Done | `SiteRec.origin`, `u.origins`; `v16_t5`: `coinsAt`'s two identical-looking producers are two identities with origins `a` and `b`; `v16_t5_lam`: bindings inside a lifted lambda are recorded in `u.lam<i>.origins` (Codex review) |
| F4 | Done on two fixtures | `ownRel`, `v16_f4`: reordering independent entries changes the table and leaves the ownership relation the same |
| T6 | Done | V13's and V15's tests unchanged; all pass |
| Criteria | Done | `lake build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory` and the check scripts pass; axioms unchanged |

## 2. Design findings

**F1. What the lifter knows at allocation that the walker reconstructs.** When the lifter hands out `site n s` or `idAt n s`, it knows the digit `n` and what receives it. That is one of: the level's own unit, another unit of the group, another lifted function, a runtime primitive (`unify`, `linAtom`), a named higher-order parameter, or a function value with no name. It also knows whether the site is in a lifted lambda, which then draws from its own supply, and which `let` or redex binder's value holds the site. The walker reconstructs the same from `G.eq_def`. To do so it has to substitute supply aliases (`zetaSupplies`), classify callbacks by type, and refuse what it cannot classify. The lifter's records need none of that. Two cases need care:

- The lifter's own D3 closures (matcher leaves, suspended sibling calls) do capture the caller's supply. They are not function values. Their sites are recorded as uses of the enclosing unit, at the digits the lifter gave them. That is right as long as each is invoked at most once on a path, which is D3's design; it is not re-proved here.
- A function value with no name (`letFn`: a let-bound function applied twice) has an unknown callee. `#logic_summary` refuses the whole request by name rather than emit a partial summary.

**F2. T3 and T6.** See finding 2 above. `mutConst_G_eq` is a plain structural induction. `dup i (constK r)` unfolds to `addTwo`'s step on the shared `r`. The mutant is dangerous only to identity-before-inlining (step V13 G3), never to semantics. So T4b cannot catch it, and the production allowlist stays.

**F3. Where emission and the walker differed.** Identities are numbered differently: the lifter in allocation order, the walker in traversal order. So T4a compares up to identities (`sameUses`, a permutation of subregion and kind pairs). With that, they are equal on `addC`, `addTwo`, `addD`, `twoHaz`, `twiceF`, `coinsAt` and `usePartial`. On `useTwice` and `lamRec` the walker refuses ("a callback that uses the supply is passed to `twiceF.L`"). A lambda whose body draws sites is handed to a lifted function, which the walker does not model. The emission is right there: each lambda gets its own summary at its own supply (`useTwice.lam0.summary`), bound by `instantiateR`. `lamRec` checks Fable's constraint: a call of the group inside a lambda is emitted as `delegate (.fn "…lamRec.G")`, never `self`. The recording did not change any `f.ctxR`: every refusal of a typing context (`noCtx`) is where it was, and the existing typing tests pass unchanged.

**F4. T4 is an equation for identity and a weaker, one-directional conformance for semantics.** T4a is the checked equation: the emitted summary equals the walker's reading, up to identities. T4b is `ConformsRef c desc`: every site the closure exposes is mentioned by its argument or covered by the description. It is not an equation, and it is one-directional. A description that covers more also conforms, so an over-covering swap would pass. T2 therefore uses two descriptions that each fail to cover the other's site. The four checks of brief T5 stay separate, and none is derived from another: identity (`identCheck`), table (`check`, through E1), composition (`traceCheck`, `covers_instantiate`), and semantic conformance (`ConformsRef`).

**F5. The coarse lemma is an iff.** `covers_instantiate` shows that `Covers` of an instantiation equals `Covers` of the summary it instantiates. Every image lies inside its delegation's region. So `Covers` can never see a callee's structure, which is stronger than the review's observation that it could miss one deletion. The precise statement is the trace.

**F6. Exchanging captures literally is already refused.** Exchanging the captures `[0]` and `[1]` of two closures fails `instUse`'s region check, as V15's `kStolen` shows. Brief test T2 was therefore built from exchanged descriptions with one capture (Fable's ruling).

**F7. Representation choices (small, reversible).**

- An emitted use has identity `[i]` (its position among the unit's records, in allocation order) and path `[n]` (its digit), or `[]` for an auxiliary called with the whole supply.
- Origins are a separate list `u.origins : List (List Nat × String)`, so `Use` is unchanged.
- The records live in an environment extension written by the lifter (generator category). The declarations are added by `#logic_summary` in `Cleap.Meta.PairTarget` (bridge category). So nothing imports `Regions` from the generator, and no module changed category.
- One request covers every unit of a lift's group. A second request for the same lift is refused, because its names exist.

**F8. What the change cost outside the step's files.**

- `Cleap.Meta.PairTarget` now imports `Cleap.Bridge.Regions` (both in the bridge category). The generator's closure therefore grows by three library modules: `Regions`, `StableIdentity` and `CaseRecIndexed`. The pins in `Cleap/Bridge/PairRouteClient.lean` and the boundary count in `Cleap/Bridge/E4Boundary.lean` moved with it.
- The self-test C3b in `scripts/test-checks.sh` removed `import Cleap.Bridge.Regions` from a copy of the registration fixtures, to check that a missing generator module is named. `Regions` is now reached through `PairTarget`, and since step E9 `SourceTrees` is reached through the fixtures E9 adds, so the test removes `Cleap.Bridge.ReachSupp` instead.
- `main` was merged several times (A1, G5, E9, R1, P15), and the audit in `Cleap/Bridge/AuditAll.lean` re-pinned each time: at the last merge 2462 generated declarations and 8495 generated proofs, the pins on `main` plus 40 declarations and 35 proofs from V16's fixtures (summary data and the new `@[logic]` fixtures). `E4Boundary` and E9's entry-point and generator counts were re-pinned the same way (50 entry points, 18 generators with several declarations).
- P15's inventory of programs without keys (`Cleap/Bridge/P15Inventory.lean`) counts V16's new fixtures: 212 instead of 206. The walk fails on `twiceF`'s callers in `V10Tests` (a function parameter; 1 + 4), and `usePartial` adds a dependent of `V7Tests.addC`'s group. None of these fixtures needs keys for V16.

## 3. Proposals for `doc/DESIGN.md` (not edited, per the brief)

- **P1.** In Q25, make the emitted summary the summary of a lifted body and keep the walker only as T4a's oracle. Record F1's two kinds of closure: rebased function values (`instantiateR`) and captured closures (hand-written levels, V15's `Closure`).
- **P2.** Generate T4b per lifted lambda. The emitter knows the lambda's body description, so it could emit `ConformsRef` for the lambda's reference term, as V13's I3 is proved for `addC`. Today T4b is proved for the fixtures only.
- **P3.** F4 in general: a theorem that `ownRel` is invariant under any permutation of independent entries. Today it is `decide` on two fixtures.
- **P4.** Once emission covers every lifted body, `sharedRecSupply` could read the emitted summary for lifted code. It would keep its refusal for hand-written levels, which the lifter does not record (finding 2).
