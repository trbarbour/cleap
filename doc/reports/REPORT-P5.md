# Report: step P5 (a pair result: the owner's instances on a split interface)

18 December 2026 · brief: `doc/TASK-P5.md` · design: `doc/DESIGN.md` Q24, D28, D39, D41, D42, L14, L17 · code: `KicsLean/SplitComplete.lean` (new), `Cleap/Std/ProdInst.lean` (new) · tests: `Cleap/Tests/ProdP5.lean` (new), `Cleap/Bridge/PairResultRun.lean` (new) · trace: `doc/TRACE.md` §72 · review during the step: Fable (rulings folded in below)

**Status: complete for P5.0 to P5.4. P5.5 (the transport experiment, optional) was not attempted.**

- No present class or theorem of the runtime changed its statement. `Completes`, `Agrees`, `Semantics`, `Normalize`, `TermTyping`, `ScopedComplete` and P4's modules are untouched; everything is added beside them.
- Every new theorem depends on at most `propext` and `Quot.sound`. Axioms are pinned in each new module. No generator was touched, so the generated-declaration audit is unchanged.
- The owner's instances live in `Cleap.Std.ProdInst`, which the `Cleap` root does **not** import (F5). Tests and bridge modules import it.

> **The split interface works, and a pair of scalars and a pair beside a number compose through it with no case split.**
>
> - **Untyped half, `Simulates`.** It is `ScopedComplete` without `model_instance`, plus three facts about holes, not one (F1). Instances exist for `N.L`, `Bool.L` and `Prod.L α β` over any fields that have it, so nested pairs too.
> - **Typed half.** This is `TermTyping`. The class `TypedInstance` the brief asks for has one blanket instance from it and adds nothing (F2).
> - **The search.** On a typed, good pair program every answer has a compatible, well-scoped map. Its value has a joint instance under one valuation, `smodel Γ a.map`, and under that same valuation it is a value of the program, so an answer of `answers Γ P` (G5, G6). Completeness (C1) holds over the split interface too.
> - **From run to joint relation (G7).** For `(free, free)`, `let x := free; (x, x)` and one choice used twice, the joint instances of the run are the four pairs, the diagonal and the diagonal. They match P3's source observations exactly.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| G1 (P5.0) | Done: the table of §2 W4, one restatement per row a pair result needs | §2 below; `KicsLean/SplitComplete.lean` |
| G2 (P5.1) | Done. `Simulates` (W1) with instances for `N.L` and `Bool.L`; `TypedInstance` (W2) with its one instance from `TermTyping`; agreement: `TypedInstance.untyped` (where the typed premises hold, the typed obligation gives `Completes.has_instance`'s conclusion, with a well-typed valuation); `N.L.both_forms`, `Bool.L.both_forms` (for a typed, good scalar term under a compatible map, both forms give an instance) | `KicsLean/SplitComplete.lean`; `ProdP5.lean` §G2 |
| G3 (P5.2) | Done. `instSemantics` (the joint meaning, the pair decoder), `instTermTyping` (the owner's `Prod.L.TY` and P4's five lemmas), `instSimulates` (`Good`, `Scoped`, `agree`, `hole_agree`, `children_ws`, `simulate`, `hole_complete` from P4's `hole_value`), `instAgrees`; `typed_has_instance`. Written by hand, generic in the field types | `Cleap/Std/ProdInst.lean`; `ProdP5.lean` §G3 |
| G4 | Done, pinned. `g4_untyped_fails`: `Completes.has_instance`'s statement at `Simulates.Good` is false for `Prod.L N.L (Prod.L N.L N.L)` (P4's `xp` under the alias map). `g4_typed_holds`: the typed obligation holds for that type; `xp` is typed; the alias map is not compatible; under the empty map the instance is `(0, (0, 0))` | `ProdP5.lean` §G4 |
| G5 (P5.3) | Done. Generic: `searchAt_wellScoped_sim`, `searchAt_agree`, `searchAt_typed_sound`, `searchAt_typed_answers`, `searchAt_complete_sim`. For pairs: `pair_search_sound`. On a run: `xySuccP_answers`, `g5_xySucc` (a guard decides `x` to `succ`; instance `(1, 0)`, also the program's value under the same valuation) | `SplitComplete.lean`; `ProdInst.lean`; `ProdP5.lean` §G5 |
| G6 | Done. Instances resolve for `Prod.L N.L (Prod.L N.L N.L)` and `Prod.L Bool.L (Prod.L N.L Bool.L)`; `g6_xp` applies `pair_search_sound` to a number beside a pair of numbers, with no meaning written field by field | `ProdP5.lean` §G3, §G5 |
| G7 (P5.4) | Done. `twoFree_run`, `twoFree_complete` (by C1 over the split interface), `twoFree_sound` (each joint instance is in `answers Γ P`), `twoFree_matches` (equal to `PairObs.twoFree_obs`); `shared_run`, `shared_matches` (the diagonal, `sharedFree_obs`); `choiceTwice_run` (the diagonal) | `Cleap/Bridge/PairResultRun.lean` |
| I1 | Done. `i1_raw`: the raw pair is typed under no context, so under neither root type | `ProdP5.lean` |
| I2 | Done. `i2_shaped`: `(0, 0)` under `smodel`; `.fail` under `DecisionMap.model []` | `ProdP5.lean` |
| I3 | Done. `i3_diagonal` (every valuation), `i3_search` (every well-typed instance of every answer, and it is an answer of the program) | `ProdP5.lean` |
| I4 | Done. `i4_none`: the search on `apart` reports no answer (kernel), `i4_no_joint` | `ProdP5.lean` |
| I5 | Done. P3's and P4's pinned tests are unchanged and pass (`Cleap/Tests/ProdP4.lean`, `ProdJoint.lean`, `PairObs.lean`) | build |
| I6 | Done. The owner check is unchanged: one owner (`ProdDiamond`'s count is still `([Cleap.Std.Prod], 171)`, since the new names are in `Cleap.Std.ProdInst`), and a second derivation is still refused (`ProdNoOwner`). Both pass in a build where `ProdInst` is in the environment (P5's tests) | build |
| Checks | `lake build --wfail`, `lake test`, `check-forbidden`, `check-classical` (the four new modules listed), `check-compat`, `check-source-deps`, `test-checks` | CI |

## 2. Design findings

**W4, the table (G1).** Every theorem that uses `has_instance` (or `ScopedComplete.model_instance`), and whether its conclusion survives with the typed form and a typed program.

| Theorem (module) | Uses | Survives typed? | Restated |
| --- | --- | --- | --- |
| `Completes.has_instance` (Completeness) | the obligation | Yes, as `TypedInstance.has_instance` under compatibility | `TypedInstance` |
| `searchAt_has_instance` (Completeness) | `has_instance`, `children_ws` | Yes, stronger: one specified valuation, well-typed, and an answer of `answers Γ P` | `searchAt_typed_sound` |
| `searchAt_wellScoped` (Completeness) | `children_ws` of `Completes` | Yes, it needs no typing | `searchAt_wellScoped_sim` |
| `searchAt_answers_good` (Completeness) | `Agrees`, W3 | Yes | `searchAt_typed_answers`, `searchAt_agree` |
| `searchAt_complete` (Completeness, C1) | `simulate`, `agree` (no `has_instance`; added at Fable's ruling, since it is the only search-level use of `simulate`) | Yes, untyped | `searchAt_complete_sim` |
| `Refining.search_has_instance` (SearchSound) | `searchAt_has_instance` per round | Yes: per round, through `searchAt_typed_sound` (`searchAt_compatible` gives compatibility for a typed `P.run n`) | Not needed: no pair program is a `Refining` yet |
| `Refining.searchOver_has_instance` (FairSound) | the same | Yes, the same way | Not needed |
| `GoodProgram.has_instance` (GoodPrograms) | the same | Yes, the same way | Not needed |
| `Transport.completes` (Transport) | transports `has_instance` | Only with a transport of `TermTyping`, the reference's typing carried to the connected type. Not built (P5.5) | No |
| reference `Pair.L`'s `Completes` (Products) | `model_instance` of components | Untyped, true only because `Pair.L.Good` has no pair hole (Y8). Typed: yes, `TermTyping (Pair.L α β)` exists (R2) | Not needed |
| `ScopedComplete.model_instance` (Products) | the obligation, at a scope | False for `Prod.L` (pair holes); dropped from `Simulates` | `Simulates` |
| `Refining.classify_witnessed` (Constrained), `witnessedX_sound` (ExactStore) | `has_instance` inside the constrained instance | Not examined: they join the instance with the store's model of the atoms, and a pair result with atoms is out of scope (W7) | No |
| Tests `Milestone.search_has_instance`, `OpenAnswer.search_has_instance`, `Fairness` | the above | Scalar programs; unchanged | No |

**Should the untyped obligation be retired for every type?** Not now. For scalars it is true and stronger: it has no context and no compatibility premise. The generator, `Transport`, `Constrained` and `ExactStore` all target it. The target should be `Simulates` plus `TermTyping` as the interface for every result type, with `Completes` kept as a derived convenience for flat types. The types that have `Completes` today (`N.L`, `Bool.L`, and connected types by transport) are exactly the types that have `Conserves` (`KicsLean/SortedAnswers.lean`, `Cleap/Meta/Connect.lean`). Retire `Completes` once the generator targets the split interface.

**F1. `Simulates` needs three facts about holes, not only `HoleComplete` (W1, disagreement with the brief recorded).** A pair reads its fields' holes at `arg t i`, outside every scope its caller has. P4's one step needed only `hole_complete`. Agreement and well-scoped children, which P4 didn't build, need two more of each field type:
- `hole_good`: a hole in scope is good. The field holes of a decided pair hole are then good in the scope extended by `(i, 2)`, and the fields' own `agree` and `children_ws` apply there (`hole_agree`, `children_ws`).
- `sem_hole`: the meaning of a hole is the decoder at its term. It links the pair decoder to the fields' meanings.
- Both hold by a constructor or by `rfl` for `N.L`, `Bool.L` and `Prod.L`.

G3 names `ScopedComplete` for `Prod.L`. It is delivered as `Simulates`: `ScopedComplete` carries the untyped `model_instance`, which is false for a pair hole, and the brief forbids changing it.

**F2. The typed half is `TermTyping`; `TypedInstance` is a name (W2, W3).** The class has one blanket instance from `TermTyping` (step R2's Z12) and can never usefully have a second. Every type with typing meets it: scalars, the reference `Pair.L`, `Prod.L`. It is kept because the brief asks for it, and nothing is built on it. Proposal 2 retires it.

**F3. Written, not generated (W5); what a second owner would repeat.** The instances are written by hand, generic in the field types, in about 440 lines: P4's `simulate` restated over `Simulates` fields, and new `agree`, `hole_agree` and `children_ws`. A second product-like owner would repeat:
- `Good` and `Scoped` (one rule per constructor);
- `agree`, `children_ws` and `simulate` (the choice, guard and cut cases are the same for every type, as the reference proofs show);
- the hole case (resolve: decided with the owner's constructor, read the field holes; undecided, the canonical hole);
- the typing table and P4's five lemmas.

Only the constructor and hole cases are specific to the type. The rest is a template that the generator already emits for connected types.

**F4. Nested pairs compose with no case split (W6).** `Simulates`, `TermTyping`, `TypedInstance` and `Agrees` resolve for `Prod.L N.L (Prod.L N.L N.L)` and for mixed fields. The type code is `.prod .nat (.prod .nat .nat)` by `rfl`. `pair_search_sound` applies to `xp` as it does to a pair of numbers (`g6_xp`).

**F5. The instances are not imported by the `Cleap` root, because of a latent generator bug.**
- Importing `ProdInst` at the root breaks `Cleap/Bridge/ExtractTests.lean`: a pair-valued `@[logic] def` (`shadowPair : Bit × Bit`) fails with "failed to synthesize `Conserves (Prod.L Bit.L Bit.L) (Bit × Bit)`".
- Cause (diagnosed by Fable, reproduced): with the instances in scope, a pair query now has `q.typed`. The generator then attempts its conservation theorem (`Cleap/Meta/Typing.lean`, around lines 425 and 440). That attempt is meant to fail quietly and record "the result type has no `Conserves` instance". The `typed` and `ctx_flat` attempts above it run with `Elab.async := false` (around lines 392 and 403); these two do not. So the theorem body elaborates asynchronously, after the attempt has counted its errors, and the error escapes.
- Fix (not made here, since `Cleap/Meta` is outside this brief): wrap the two iff attempts in the same scope as their neighbours. After that, importing `ProdInst` at the root should be harmless. Pinned reasons and audit counts will move, since pair queries gain `q.typed`, so that import is a follow-up of its own.
- Meanwhile a client could declare its own instance for `Prod.L` (an orphan). That risk is accepted for now.
- **Follow-up (after PR 156 made the fix):** the `Cleap` root now imports `ProdInst`. Two pins moved, as expected: `hPairRes` (a pair of `Bit` constants) is now typed and reported "not conserving: the result type has no `Conserves` instance" (`Cleap/Bridge/TypingSourceTests.lean`), and the bridge audit counts 632 generated proofs instead of 628 (`Cleap/Bridge/Axioms.lean`). Modules that import `Cleap.Std.Prod` but not the root (the tests through `Cleap.Tests.Basic`) still don't see the instances, so `pairN` in `Cleap/Tests/SortedAnswers.lean` stays untyped. Making the instances visible wherever the lift is would mean moving them into the owner module or making clients import one owner module that bundles both (proposal 7).

**F6. `LawfulAlts` for pairs stays open (W9).** Three things are missing:
- The class takes `[Agrees α β] [Completes α β]` as parameters, though `need_le` uses neither. `Completes` can never be instantiated for pairs (G4), so neither can `LawfulAlts`.
- There is no `BranchTerm` for `Prod.L` (the branch search, step S7's ground).
- The generator emits `instLawfulAlts` and `need_le_map` with those parameters (`Cleap/Meta/Connect.lean`), so the change needs a generator edit too.

P3's bound (`Prod.L.AW`) is not the obstacle.

**F7. What a common model is not (W7).** The common model is a model of the decisions: `smodel Γ D` completes the map by type-code witnesses. It does not see atoms. A pair result with atoms is out of scope, and `classify_witnessed` and `witnessedX_sound` are not restated.

**F8. Order and partial pairs (W8).** Left then right, as the generated probe does (`ProdStep.probe_mk`, reused by `agree` and `children_ws`). `(zero, failed)` has no total instance (P4's `e3_*`, unchanged). Nothing swaps the order.

**F9. Transport for a type with parameters (P5.5): not attempted.** Before a reusable transport from the reference `Pair.L`, W5 requires proof that it preserves probes, field types and decoding. With `TermTyping` on both sides (R2's for `Pair.L`, this step's for `Prod.L`), a transport needs a reference isomorphism with type parameters. `KicsLean/Transport.lean` has none: its `RefIso` is for one closed type. It would then carry `Simulates` and `TermTyping`, not `Completes`.

**F10. What `source` for a pair result needs next.**
- The generator fix of F5, then `ProdInst` at the root.
- A `Conserves` (or `ConservesScoped`) instance for `Prod.L`, from the scoped repair, so that the typed and raw relations agree for pair results.
- A faithful encoding of pairs (`Cleap.Bridge.Faithful`).
- A pairing whose observation is the joint relation. G7 is the hand-proved prototype of that pairing for three programs.

**F11. Lean details.**
- `rfl` decides a run's answer list when the maps are empty or the values contain no reduced choice. For `choiceTwiceP` it got stuck, so the tests use `decide +kernel` on the list of maps and recover the values by agreement (`choiceTwice_run`).
- A term argument of `ProdJoint.sem` needs a type ascription when the field result types are only outParams.

## 3. Proposals for `doc/DESIGN.md`

1. **Q24.** The split interface is built: `Simulates` (untyped, at a scope, three hole facts) and `TermTyping` (typed). Record F1's two extra hole facts. Record that the owner's instances exist (`Cleap/Std/ProdInst.lean`) and are imported by clients until the F5 fix.
2. **W2, W3.** Name `TermTyping` as the typed half and retire `TypedInstance` at the next design update (F2).
3. **The target interface.** `Simulates` plus `TermTyping` for every result type. `Completes` stays as a derived convenience for the flat types, the same types that have `Conserves`, until the generator targets the split interface.
4. **D42.** The owner's instances are written by hand. A second owner would repeat the template of F3; generating it, or a parametrised transport (F9), is the next decision.
5. **Q7 (`LawfulAlts`).** Drop `Agrees` and `Completes` from the class parameters, and change the generator's emission to match (F6).
6. **Generator bug (F5).** Run the two conservation attempts in `Cleap/Meta/Typing.lean` with `Elab.async := false`, like their neighbours. Then import `ProdInst` at the `Cleap` root as its own follow-up. *Done: PR 156, and the root import after it.*
7. **D42, one owner.** The owner check covers the lift only. Extend the rule to the owner's instances: clients should see them wherever they see `Prod.L`, through one module that bundles the lift and its instances.
