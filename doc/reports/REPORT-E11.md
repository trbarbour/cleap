# Report: step E11 (the number type as an owned lift; the last constants out of the test namespaces)

20 December 2026 · brief: `doc/TASK-E11.md` · review: `doc/REVIEW-M1-R2-A2-U2-G7-P16-V17-E10-I4a.md` (E10 proposals 1–3) · trace: `doc/trace/E11.md` · Fable's ruling (pins): summarised in §2 F4

**Status: E11.1 to E11.4 done.** No generated theorem a user reads changed its statement apart from the homes of the moved constants (`Cleap.Std.add.L …`, `KicsLean.num`). The R9 exception list is empty and the public-constants allowance is gone (criterion 2). The per-module pins changed only for the new E11 modules and for the correction of how pins count (F4); without that correction one unrelated pin (`V5Emission`) would have moved (criterion 3, see F4).

## 1. Decisions and tests

| Item | Status | Evidence |
| --- | --- | --- |
| D1 | Done. `Cleap.Std.N` is in `liftOwners` (owner and deriving module `Cleap.Std.Peano`, bridge part `Cleap.Bridge.PeanoBridge`); the owner scan and Y7 cover `N.L`; contract `Cleap.Std.Contract.nat`. | `Connect.lean`, `Contract.lean`, `E6Tests` |
| D2 | Done. `HoleScalar N.L` and `AtomField N.L` (and the constant rule `const_n_zero`, which needs the hole reading) are in `Cleap.Bridge.PeanoBridge`, which imports the classes. `AtomField` moved to `Cleap.Bridge.PairEnvAtomField` (name kept) so that the bridge part sits between the class and `PairEnvAtom`; `PairEnvAtom`, `Binder` and `PairEnvGuardTests` import the bridge part. | `PeanoBridge.lean` |
| D3 | Done. **Canonical:** `HoleFree N.L`, adopted by the owner as `Cleap.Std.N.L.NoVar` with `instHoleFree` and the laws `NoVar.not_hole`, `NoVar.not_guard` (a contract row "hole freedom"): the count gate (`count_gate`) needs it for any number query, and a client can no longer supply it. **Local:** `GroundRead N.L N` (`Cleap.Tests.Capsule`; its proof uses a test lemma; `CapsuleCount` and `E7GateBypass` use it by `attribute [local instance]`) and `Embed Empty N.L` (`Cleap.Tests.Capability`, a negative test). The fixture `E6GateFixture` dropped its own copy of `HoleFree` and uses the owner's. | `Peano.lean` |
| D4 | Done. `E11ClientAB` (owner first) and `E11ClientBA` (competing instance first) import the bridge part and `E11RogueNumber`'s competing `HoleScalar N.L`: instance resolution picks the competing one in the first order and the owner's in the second; the scan refuses both. Only then was E10's two-instance pin replaced by the owner-scan checks `natDecision`, `natFindings`. | `G6Tests.lean` |
| D5 | Done. `KicsLean.Tests.Milestone.num` → `KicsLean.num`; `Cleap.Tests.Constraints.add` → `Cleap.Std.add` (with every generated name). One change, two namespaces (the runtime's numeral is `Nat → GTerm`, beside `KicsLean.N.L.decode`). No alias. The allowance and its mechanism are removed. | `Numerals.lean`, `Add.lean`, `Audit/Types.lean` |
| D6 | Done. `readRecordExt` keeps every module's records; `readRecord?` returns one theorem however many modules recorded it, and refuses two different ones, naming each with its module, sorted (so the message is the same in either import order). A request, or a third registration, in a module that imports both is refused. | `GraphGen.lean`; `E11Diamond*` |
| D7 | Done. Registration still checks shape only; `sq_read` (right side = left side) is accepted, and `sq.soundAtRead` depends on `propext`, `Quot.sound` and is audited with every generated claim. | `E11DiamondAB` |
| D8 | Met by step E10, unchanged: `Reach.absent` is false on an incomplete walk and `Reach.unexpanded` names what was not expanded. | `G6Tests.lean` |
| T1 | Done: `rogueEmbed` refused; the contract without its "hole freedom" row reports the owner's instance. | `E11RogueNumber`, `E6Tests` |
| T2 | Done, both orders. | `E11ClientAB`, `E11ClientBA`, `scripts/test-checks.sh` §6 |
| T3 | Done. `Cleap/Bridge/E11Client.lean` imports library modules only, names `N`, `gn` (`open Cleap.Std (N gn)`), `num` (`open KicsLean (num)`), `Cleap.Std.add` in a query, and runs `#logic_graph … public x`, `_sound`, `_covers`, `#logic_neg_table`. | `E11Client.lean` |
| T4 | Done. A fixture declares a lifted addition at the old name `Cleap.Tests.Constraints.add` and a library-namespace caller; the audit fails, naming `add.L`, `add.G` and their matchers. | `E11PublicConst.lean` |
| T5 | Done: diamond in both orders; the same theorem registered by two modules, used once. | `E11Diamond*` |
| T6 | Done. | `E11DiamondAB` |
| Criterion 1 | Met, apart from the moved constants' homes. | — |
| Criterion 2 | Met: exception list empty, no allowance. | `lake test`, `AuditAll` |
| Criterion 3 | Met after F4's correction: the pins that moved are `PairGenReg` (+1), `V5Emission` (−2) and `B7Names`/`B7NamesOne` (merged), all by the counting fix, plus the new E11 modules' pins. | `Audit/pins/` |

## 2. Findings

**F1. Which test instances became canonical** (D3): `HoleFree N.L` only. See D3 above.

**F2. Every consumer the combined-tree check found.** On `main` 79419e6, then refreshed on `main` 0491f51 (after I4a, A3, R3): renaming by text left two uses that resolved differently, both caught by the build. `KicsLean/ReferenceMilestone.lean` (namespace `KicsLean.Tests.Milestone`) wrote `num`, which after the move resolves to `KicsLean.Tests.num` (a function to `N.L`): now `KicsLean.num`. `Cleap/Tests/Constraints.lean` (namespace `Cleap.Tests.Constraints`) wrote `add` and `add.L` unqualified: now qualified. The 39 other files were mechanical; the refresh brought no new use of the old names.

**F3. A logic definition has no plain constant** (usability). `open Cleap.Std (add)` is refused ("unknown constant"): `@[logic] def add` declares `add.L`, `add.G`, the skeleton `LogicSkel.Cleap.Std.add`, but no `Cleap.Std.add`. A client writes `Cleap.Std.add` in a logic body (resolved by the surface's stubs) or opens the whole namespace. Also: `KicsLean.num` and `Cleap.Std.gn` are the same function (`E11Client.num_eq_gn`, by induction); two names for one numeral.

**F4. Pins counted per record, at the last recorder** (Fable's ruling, no escalation). Adding `E11Client` changed `V5Emission`'s pin. `Cleap.Std.add.toRef_rec` is declared in `PairGenReg` but recorded in `generatedProofExt` by `PairGenReg`, `V5Emission` and now `E11Client` (a generator records a lemma it found already declared); the audit profiled it once per record and `pinTable` counted each, under the last recording module. That contradicts integration rule 2 ("per declaring module") and couples branches the way I2 meant to stop. Fixed in `Audit/Coverage.lean`: each generated `decl`/`proof` counts once, under `env.getModuleIdxFor?`; one name with two profiles is reported. `#guard`s cover a proof recorded by three modules. Fable asked for this as its own PR ahead of E11; this thread can push only its own branch, so it is a separate commit in this PR, for the integrator to take first or with it.

**F5. Contract rows for a number** (asked by the brief): terms (`NonDet`, `Normalize`), lifting (`Lifted`, `Embed`, `Known`), meaning (`Semantics`, `Simulates`, `Agrees`, `Completes`, `LawfulProbe`, `MonoSem`, `KnownMono`), conservation (`Conserves`, `ConservesScoped`), typing (`TermTyping`, `TypedShape`), order (`ApproxOrder`, `ApproxRefl`, `MonoTarget`), unification (`Unify`), scope (`ScopeShape`, `HoleSW`, `KnownSW`, `EmbedSW`), branching (`BranchTerm`, `AltShape`, `LawfulAlts`, `LawfulBProbe`), demand bound (`DemandBound`), generator facts (`KeyShape`, `KnownPosts`, `EmbedPosts`), legality (`LegalShape`, `LegalProbe`, `LegalHole`), joint meaning (`JointSem`, `LawfulJoint`), and hole freedom (`HoleFree`, facts `N.L.NoVar`, `not_hole`, `not_guard`): 14 rows, 38 instances, each in its row. The bits' 13 rows plus hole freedom. The bridge part's instances are in no row (a contract lists runtime capabilities; the owner scan checks where bridge instances come from).

## 3. Proposals for Tim (`doc/DESIGN.md` not edited)

1. **One numeral** (F3): `Cleap.Std.gn` and `KicsLean.num` are equal; keep one and state the other as an alias or a lemma, in a step that may change statements.
2. **Stop re-recording generated lemmas** (F4): a generator that finds a lemma already declared should not record it again in its own module. F4's fix makes the pins independent of it; the records and E8's extension deltas still carry the duplicates.
3. **A plain constant for logic definitions, or a documented open** (F3): either `open Cleap.Std (add)` works, or the user manual says to qualify.
