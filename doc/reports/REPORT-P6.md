# Report: step P6 (the branch search and the claims off unconditional instantiation)

18 December 2026 · brief: `doc/TASK-P6.md` · design: `doc/DESIGN.md` Q24, D39, D41, D42, L14, L16, L17 · code: `KicsLean/Branch.lean`, `KicsLean/BranchSearch.lean`, `KicsLean/BranchTransport.lean`, `KicsLean/AltBound.lean`, `KicsLean/SplitComplete.lean`, the branch, search and bound modules below them, `Cleap/Bridge/Statement.lean` (binders), `Cleap/Meta/Connect.lean`, `Cleap/Meta/Capability.lean`, `Cleap/Std/` · tests: `Cleap/Bridge/P6Client.lean`, `Cleap/Bridge/ProdOwnerOnly.lean`, `Cleap/Bridge/ProdCoreOnly.lean` (new) · trace: `doc/TRACE.md` §76

**Status: complete for P6.0 to P6.5.** The optional `BranchTerm` for `Prod.L` (J9) was not attempted: it is not short (§3).

> **Nothing below a claim needed the untyped existence of an instance.** The census found four uses of `Completes` below the claims: goodness, one step of simulation, agreement with well-scoped children, and nothing else. `has_instance` is used by no theorem a claim depends on. So the branch search, its bound law, the claim statements and the generator moved to scoped simulation and typing with no proof rewritten beyond renaming.
>
> - **The bound law reads the probe only.** `LawfulAlts` now takes a new class `BranchProbe` (the probe, with no semantic class); `BranchTerm` extends it.
> - **The branch interface.** `BranchTerm α β` takes `[Simulates α β] [TermTyping α β]`. Goodness is `Simulates.Good []`; for every flat type it is the same predicate as `Completes.Good` by definition, so every registered claim kept its statement up to the binders and no `#logic_record` pin changed.
> - **The claims.** `Certified.of_good_typed`, `SourceSound.of_semA`, `coversObs_of_derivation`, `covered_of_cmpF`, `Correct.of_claims` and `Correct.toReader` reach neither `Completes` nor `Agrees` through any constant (`#reaches`, pinned). A generic client with no `Completes` in scope proves certification, soundness, coverage from a derivation and correctness.
> - **One owner module.** `Cleap.Std.Prod` exports the lift and the owner's instances together. A module that imported the lift alone used to see no instances; one test module's pair result is now typed (`SortedAnswers` M3, the only record that changed).

## 1. Criteria, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| G1 (P6.0) | Done. The census of §2, made by a walk of the environment from the four claim theorems (every constant, no boundary), before any edit | §2 |
| G2 (P6.1) | Done. `class BranchProbe (α)` with `bprobe` only; `class LawfulAlts (α) [NonDet α] [BranchProbe α] [AltShape α]`; `LawfulAlts.need_le_map` without `β`. Instances for `N.L` and `Bool.L` unchanged; the generator's `T.L.instLawfulAlts` drops `(β := ...)`. `#reaches KicsLean.LawfulAlts KicsLean.Simulates`: does not depend (pinned) | `KicsLean/AltBound.lean`, `KicsLean/Branch.lean`, `Cleap/Meta/Connect.lean`; `P6Client.lean` |
| G3 (P6.2) | Done. `BranchTerm α β [Simulates α β] [TermTyping α β] extends BranchProbe α`; `erase_good`, `realize_good` at `Simulates.Good []`. `branch_sound`, `branch_instance` use `Simulates.agree` (at the empty scope, `ScopeSat.nil`), `bchildren_valid` uses `Simulates.children_ws`, `covers_step` uses `Simulates.simulate`. Every theorem of `BranchSearch`, `BranchPrune` (`searchP_sound`, `searchP_covers`, `searchP_witnessed`), `BranchRounds`, `BranchPar`, `BranchReserve`, `BranchDelivery`, `IndexedRounds`, `LocalDiscovery`, `Derive`, `Legal`, `KeyShape`, `StoreBuilt` (`searchIStages_cert`, `run_witnessed_any`, `run_stream_stop_any`) and the rest of the branch stack restated over `[Simulates α β]`. `Transport.simulates` (new) gives a generated type the instance | `KicsLean/Branch*.lean` and the modules named; `KicsLean/BranchTransport.lean` |
| G4 (P6.3) | Done. `Certified.of_good_typed`, `SourceSound.of_semA` (and `.of_answersA`, `.of_sourceLevelA`), `ViewLaws.sourceSound`, `ViewDefined.candidate`, `SourceSound.toReader`, `Correct.toReader`, `coversObs_of_derivation`, `covered_of_cmpF`, `sourceSound_of_snd`, `sound_of_snd` over `[Simulates α β]` and `Simulates.Good []`. Every registered claim re-checked by the build: the `#logic_record` and `#logic_claims` pins pass unchanged | `Cleap/Bridge/Statement.lean`, `PairRoute.lean`, `PairGenRules.lean`, `PathRun.lean` |
| G5 (P6.4) | Done. `P6Client.certified`, `sourceSound`, `covered_of_derivation`, `correct` in a section over `Simulates`, `TermTyping`, `BranchTerm` for an abstract type. `Completes α β` fails to synthesize there even given `Agrees` (pinned) | `Cleap/Bridge/P6Client.lean` |
| G6 | Done, pinned. `P6Client.g6`: the untyped existence fails for P4's good, typed `xp` (`g4_untyped_fails`), the typed lemma `wellTyped_instance` holds for that type, and the alias map is not compatible | `P6Client.lean`; `Cleap/Tests/ProdP5.lean` |
| I1 | Unchanged except one. Every `#logic_record` pin passes. One `#logic_typing` pin changed: `SortedAnswers.pairN`, from "not typed: a pair-valued result ... needs a semantics and instances for `Prod.L`" to "typed: pairN.typed; not conserving: the result type has no `Conserves` instance". Its module imports the lift through `Cleap.Tests.Basic`, which now brings the owner's instances (J8) | `Cleap/Tests/SortedAnswers.lean` M3 |
| I2 | Re-pinned. Generated proofs: +1 per connected type (`T.L.instSimulates`, profile `propext + Quot.sound`): 2420 → 2426 in the whole tree (six connected types). +1 (`pairN.typed`) where `SortedAnswers` is in scope, +2 in `AtomPairedGen` (two pair-valued queries now typed), so 2429 in the whole tree. After merging P7, its two modules' pins (`PairSourceGen`, `PairSourceNest`) gain +2 each, the same `instSimulates` of their connected types. Generated definitions unchanged (1061) | `Cleap/Tests/Audit.lean` and the five module pins |
| I3 | Done. A module that imports `Cleap.Std.Prod` only sees `Semantics`, `TermTyping`, `Simulates`, `Agrees` for `Prod.L N.L N.L` and a nested pair; a second `deriving Lifted for Prod` is refused, naming the public module | `Cleap/Bridge/ProdOwnerOnly.lean` |
| I4 | **Documented as internal**, not flagged. `Cleap.Std.ProdCore` says so in its header; a module that imports it alone sees the lift without `Semantics` (pinned). The owner check is about derivations and does not flag an import (§3, proposal 4) | `Cleap/Bridge/ProdCoreOnly.lean` |
| I5 | Unchanged. P3's, P4's and P5's pinned tests pass (`ProdP4.lean`, `ProdP5.lean` without its four `TypedInstance` examples, `ProdJoint`, `PairObs`, `PairResultRun`). `ProdDiamond`'s owner count is `([Cleap.Std.ProdCore], 171)`: the same 171 constants, from the internal module, which is where the lift is now derived | build |
| I6 | Listed below. Public theorems whose statement assumes `Completes`: 48, in 12 modules, all on the binding-only search (steps 2c to R1, C1, C2, F1), none in the branch stack or the bridge | `P6Client.lean` (counts per module, pinned) |
| Checks | `lake build --wfail`, `lake test` (R1 to R9; 12326 declarations, none needs `Classical.choice`), `check-forbidden`, `check-classical` (the three new modules listed), `check-compat`, `check-source-deps`, `test-checks` | CI |

**I6, the list.** Each concludes about the binding-only search (`Refining.search`, `searchAt`, the exact and constrained bridges, the fair search, capsules), whose instances are under arbitrary coherent valuations, not well-typed ones: the untyped result J1 allows. Uses of `has_instance` itself: `searchAt_has_instance`, `classify_witnessed`, `witnessedX_sound`; of `simulate`: `searchAt_complete`, `searchAt_complete_of_finite`; the rest pass goodness through.

| Module | Theorems |
| --- | --- |
| `Accumulated` | `Refining.search_complete`, `earlier_answer_covers`, `suppressed_covers` |
| `Capability` | `Capability.exact_of` |
| `Capsule` | `capsule_decided_agree`, `capsule_decided_eq`, `capsule_isEmpty_iff`, `capsule_mem_iff` |
| `Completeness` | the four fields, `searchAt_answers_good`, `searchAt_complete`, `searchAt_has_instance`, `searchAt_wellScoped`, `theoremE` |
| `Constrained` | `bridge_complete`, `bridge_exhaustive'`, `classify_witnessed`, `witnessed_sound` |
| `ExactStore` | `bridgeX_complete`, `bridgeX_exhaustive'`, `witnessedX_sound` |
| `FairDiscovery` | `answers_discovered`, `searchFair_discovers`, `searchOver_discovers`, `derivation_of_sem`, `searchAt_complete_of_finite`, `sem_of_derivation` |
| `FairSound` | `searchOver_answers`, `searchOver_answers_of_covers`, `searchOver_complete`, `searchOver_covers_iff`, `searchOver_exact`, `searchOver_has_instance`, `searchOver_not_answers_of_empty` |
| `GoodPrograms` | `Tests.GoodProgram.complete`, `.has_instance`, `.wellScoped` |
| `MonoSem` | `Refining.not_answers_of_empty'` |
| `OpenAnswer` | `Refining.answers_of_covers`, `covers_iff`, `not_answers_of_empty` |
| `SearchSound` | `Refining.search_answers`, `search_exact`, `search_has_instance`, `search_wellScoped` |

## 2. The census (G1, J2)

Made before any edit, at `e3636c4`, by walking the kernel terms reachable from `Certified.of_good_typed`, `SourceSound.of_semA`, `PairRoute.covered_of_cmpF` and `Correct.of_claims` (3125 constants), and recording for each declaration that takes `Completes` or `Agrees` which fields its own term uses.

| Declaration below a claim | Field used | For what | Does the typed form with a compatible map serve? |
| --- | --- | --- | --- |
| `BranchTerm.erase_good`, `realize_good` (class laws) | `Completes.Good` | erasure and realisation keep goodness | Not needed: goodness at the empty scope, `Simulates.Good []` |
| `bchildren_valid` | `Good`, `children_ws` | the children of a valid branch are well-scoped (W3, one node) | `Simulates.children_ws` at the empty scope; compatibility is already carried by the search (`children_compatible`) |
| `branch_sound`, `branch_instance` | `Good`, `good_scoped`, `Agrees.agree` | S1: the realized term's meaning is its probe's value's | `Simulates.agree` at the empty scope, under `σ` satisfying the well-scoped map (`WellScoped.models`) |
| `covers_step` | `Good`, `simulate` | one step of the search along a valuation | `Simulates.simulate` at the empty scope |
| `DemandBound`, `derive_aux`, `dstep`, `derivation_of_semA_legal`, `no_refusal_legal`, `pbfs_valid`, `searchP_*`, `searchP_witnessed_model`, `run_stream_stop_any`, `searchIStages_cert`, the claim theorems | `Good` | passed through | `Simulates.Good []` |
| `Transport.completes` (generated types) | every field | the generated types' instance | replaced, for the branch stack, by `Transport.simulates` |
| — | `has_instance` | **no use below a claim** | — |

So no use truly needed the untyped form. `has_instance` is used only by the binding-only search's theorems (I6), by `Transport.completes`, and by the counterexample's tests.

## 3. Design findings

**F1, the census answers Q24 for the branch side (J1, J4).** The branch search used `Completes` for goodness and for three one-node facts that `Simulates` states at a scope. Erasure and realisation needed **nothing** of a compatible map: they need only that goodness and typing survive them (`erase_good`, `realize_good`, `erase_typed`). Compatibility is used where it was before, by typing, through `searchAt_compatible` and `children_compatible`; no theorem of the branch side asks for an instance under a map. The existence of an instance enters the claims only through typing (`TermTyping.sem_value` under `smodel`), which is J4's typed existence.

**F2, the bound law (J3).** `need_le` mentions only the probe. With `bprobe` in its own class, `LawfulAlts` has no semantic parameter, and a type with a branch probe and an alternatives bound can state the law before it has a semantics. One Lean fact shaped the change: a structure that `extends` another gets no constant for the inherited field, so `BranchTerm.bprobe` no longer exists. The probe is `BranchProbe.bprobe` everywhere (190 uses in 24 files, renamed mechanically).

**F3, no registered claim lost or gained an assumption (J6).** The statements differ only in their binders: `[Simulates α β]` for `[Agrees α β] [Completes α β]`. Their goodness hypothesis reads `Simulates.Good []`, which for `N.L`, `Bool.L` and every generated flat type (by transport of both) unfolds to the same predicate as `Completes.Good`. The scalars lose nothing: each has both instances.

**F4, the generator (J3, J8).** It emits `T.L.instSimulates` by `Transport.simulates`, besides the instances it emitted before (`Agrees`, `Completes` stay, the stronger untyped result for flat types). The query's `good` theorem is still `GoodAtEveryFuel`, stated with `Completes.Good` (`KicsLean/Capability.lean`). It matches the claims' `Simulates.Good []` only once the instances are known, which `mkAppM` doesn't wait for. The claims checker (`Cleap/Meta/Capability.lean`) now builds `Certified.of_good_typed` and `Correct.toReader` with `mkAppLate`, which retries an argument after the instances are synthesized. The checker also read the claim statements' arguments at fixed positions (seven instances); they are read through `claimArg k` now (six).

**F5, the owner (J8).** `Cleap.Std.Prod` is the public module: it imports `Cleap.Std.ProdCore` (the former `Prod.lean`, internal: the derivation and the typing table) and `Cleap.Std.ProdInst`. The owner record is now a `LiftOwner` with the public module, the deriving module and the owner's modules; refusals name the public module. A visible consequence: modules that saw the lift through `Cleap.Tests.Basic` now see the instances, so a pair result is typed there (I1). That was REPORT-P5's proposal 7.

**F6, the typed existence (J7).** `TypedInstance` and its one instance are gone. The lemma is `wellTyped_instance` (a corollary of step R2's `wellTyped_has_instance`), and the agreement with the untyped shape is `wellTyped_instance_untyped`. Nothing in the tree needed the class.

**F7, what `BranchTerm` for `Prod.L` would still need (J9).** The interface no longer keeps it out. The work that remains is the owner's branch probe and its laws: a `bprobe` for pairs that passes a guard's atom to the search, erasure and realisation of a pair term and `semA` for pairs, with `semA_realize`, `bprobe_cases`, `bprobe_realize`, `assume_extends` and the three guard laws; `erase_good` and `realize_good` against P4's goodness rules for pairs; `erase_typed` against `Prod.L.TY`; and, for the generated route, `LawfulBProbe` and a `LawfulAlts` instance. An atom on a pair's field is `doc/TASK-S8.md`, and a view of a pair result for the claims is `doc/TASK-P7.md`. None of it is short, so it was not attempted.

**F8, what a second owner would repeat (out of scope, D42).** Step P5's template is six modules for one owned type: a deriving module with the table, the joint meaning, one step of simulation, the common model, the instances and the public module, plus an entry in `liftOwners`. Only the entry and the public module are mechanical. The rest is the proof of the type's simulation and typing.

## 4. Proposals (for `doc/DESIGN.md`; not edited)

1. **Q24, record the branch interface.** `BranchTerm α β [Simulates α β] [TermTyping α β] extends BranchProbe α`, with goodness at the empty scope; `LawfulAlts` over `BranchProbe` and `AltShape` only.
2. **D41, state the query's goodness over the split interface.** `GoodAtEveryFuel` (and the generated `q.good`) at `Simulates.Good []`. `mkAppLate` would then be unnecessary, and the claims would stop naming `Completes` even through the generated evidence. The binding-only theorems that take `GoodAtEveryFuel` (`Capability.exact_of`) need `Completes.Good`; for flat types the two are equal by definition, so a bridging lemma per flat type, or moving those theorems too, would be the cost.
3. **Q24, the binding-only search next.** The 48 theorems of I6 are the remaining users of `Completes`. Most pass goodness through or use only agreement and well-scoped children, which `Simulates` states; three use `has_instance` and one pair (`searchAt_complete`, `searchAt_complete_of_finite`) uses `simulate`. A census like §2 for them would say which can move.
4. **D42, the owner check for instances.** The check refuses a second derivation. It doesn't refuse an `instance` of a runtime class for an owned lift declared outside the owner's modules, and it doesn't flag a module that imports the internal module alone (I4). The record now lists the owner's modules, so both checks could be added where the generator reads instances.
5. **D41, read claim statements by name, not position.** `claimArg` keeps the positions in one place, but a change of binders still shifts them. Reading the explicit arguments of a claim statement by the binder names of its definition would not.

## 5. Coordination

The siblings were told before the PR: B6 (the claims commands, `Cleap/Meta/Capability.lean`) about `claimArg`, `mkAppLate` and the six instances; V7 (the emitters) about `BranchProbe.bprobe`, the binders and `instSimulates`. P7 and S8 build on the present interfaces and are re-based by whoever merges second.
