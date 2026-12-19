# Report: step E5 (what a generator records; instances on owned lifts; classification by purpose; the role table)

19 December 2026 · brief: `doc/TASK-E5.md` · design: `doc/DESIGN.md` D29, D32, D42, L13, L16, L22 · code: `Audit/Registration.lean` (library `AuditRegistration`: the registration check), `Cleap/Meta/Capability.lean` (`#logic_owner_scan`, the versioned role table), `Audit/Coverage.lean` (the owner scan over every environment, `--owner-scan`), `Cleap/Source/Witnesses.lean` (new source module), `Cleap/Meta/Inventory.lean`, `Audit/Inventory.lean` · tests: `Cleap/Bridge/E5Registration.lean` (C1–C3, C2 per generator), `Cleap/Tests/E5RogueInstance.lean` (fixture, C4), `Cleap/Bridge/E5OwnerScan.lean` (C5), `Cleap/Bridge/E5Roles.lean` (C9), `scripts/test-checks.sh` §6 (C10) · trace: `doc/TRACE.md` §95 · Fable's ruling (no escalation): `/mnt/project-files/e5/fable-ruling.md`

**Status: complete.** E5.1 to E5.5 merged in PR 191 with C2 *not yet met* for the lifter, on Fable's ruling: one generated definition per lifted type, `T.L.instLifted`, was emitted and recorded nowhere, pinned as a known gap. Follow-up **E5.1b** (after V9 and V10 merged) adds it to the lifter's `recordGenerated` in `Cleap/Meta/Types.lean` and empties `knownUnrecorded`: every lifted type's instance is now audited directly, all with profile `none`, and the audit's pin moves from 2016 to 2044 generated declarations. No statement changed and no declaration was renamed.

> **Headline 1 (D29).** The registration check runs every generator entry point in a controlled invocation and accounts for every constant the environment gained. It found one real gap: `T.L.instLifted`, the `Lifted` instance the deriving handler emits, is not in `generatedExt`, so the audit checks it only when something recorded happens to use it. Everything else is accounted for by a written rule: recorded, the lifted types, `@[logic]` skeletons as source, or one of Lean's auxiliaries by a named clause.
>
> **Headline 2 (D42).** The owner scan, independent of claims, found one exported instance on an owned lift outside its owner on `main`, in a test of step B7 (now local), and none since. A fixture exporting a low-priority `NonDet (Prod.L α β)` from outside the owner, selected by no claim, is flagged; the same instance local to a section is listed and not flagged.

## 1. Criteria, tests and checks

| Item | Status | Evidence |
| --- | --- | --- |
| E5.1, J1–J3 | Done | `#registration_check <command|attribute|deriving> E in cmd`: elaborates `cmd` with asynchronous elaboration off, takes the constants added, and classifies each (§2 F1, F2). `#registration_entry_points` enumerates the generator's entry points from the environment: every command elaborator, attribute and deriving handler declared in a generator or reusable-bridge module of the inventory, 36 today. Twice the check caught an entry point without a fixture: this step's own `#logic_owner_scan` on the first full build, and step V10's `#logic_rec_supply` when `main` was merged (both now have one; V10's records its equation in `generatedProofExt`, remainder empty). `#registration_complete` fails on a generator module the fixtures do not import (Codex review: otherwise a generator in a new module would go unseen; nine were missing and are now imported), an entry point with no fixture, a fixture of a non-entry point, or a known gap that no check met |
| C1 | Done | A synthetic generator `#e5_bad_gen` declares `e5bad1`, `e5bad2`, records the first: fails, naming `e5bad2`. A second declares a name extending a recorded one and a `match`: fails, naming all three (`e5bad3.extra` is not admitted by prefix). Pinned in `E5Registration`; `test-checks.sh` §6 runs a fresh one from a scratch file |
| C2 | Met for all 36 entry points (the lifter since E5.1b) | Every fixture pinned with its counts (recorded, types, source, auxiliaries, known, remainder) and the clause per auxiliary. The lifter's fixtures (recursive `Tree`, parameterised `Box`, mutual `Ev`/`Od`, plain `Col`) each leave `T.L.instLifted`, held in `knownUnrecorded` (5 names). The set fails if it grows or an entry stops appearing |
| C3 | Done | `missingChecks` tested by `#guard`; `test-checks.sh` §6 turns the `#logic_tier` fixture into an `excluded` one in a scratch copy, and `#registration_complete` fails naming `Cleap.Meta.elabLogicTier` |
| E5.2, J4–J6 | Done | `#logic_owner_scan [all]` (`Capability.lean`): every instance of a runtime class (a class declared in a library module) whose argument's head is an owned lift (`liftOwners`), with its module and scope (global, scoped, local); flagged when not local and the module is outside the owner's set (`Cleap.Std.ProdBranch` included). The class's arguments are normalised, so an instance on a reducible alias of a lift is seen (fixture `rogueAlias`). `lake exe coverage` runs the scan in the main environment and in each module loaded on its own (J6) and fails on a flagged finding; `--owner-scan M…` scans named modules |
| C4 | Done | `Cleap/Tests/E5RogueInstance.lean` exports `rogueNonDet` (priority low) and a scoped `rogueScoped`: both flagged, pinned; `coverage --owner-scan Cleap.Tests.E5RogueInstance` exits 1 naming `rogueNonDet` (`test-checks.sh` §6) |
| C5 | Done | `Cleap/Bridge/E5OwnerScan.lean`: inside a section with a local instance, 52 instances, 0 outside, the local one listed "local, not flagged"; after the section, 51 |
| C6 | Done | On `main`: one finding, `B7Owners.localBits` (exported by a B7 test), made local; then 55 instances on owned lifts, none outside its owner, in the main environment and in each module loaded on its own (§2 F5) |
| E5.3, J7, J8 | Done | §2 F6, F7 |
| C7 | Done | Table in F6: each of the eleven with its category and reason; the three whose import was dropped compile without it |
| C8 | Done | `Cleap/Bridge/E3Census.lean` and `E3Isolation` unchanged and passing after the move (census of both clients equal, checked in isolation and together) |
| E5.4, J10 | Done | `viewFactFamilies` (`ViewDefined`, `ViewPartialAt`, `SpecInhabited`, `SpecPositives`, `SpecEmpty`, `LossAt`) and `rawRouteFamily` (`SourceLevel.of_raw`: `hS`, `h`), version 1 each; every reader that took `getAppArgs.back!` or a position now decodes by name; `familyAt` refuses an unknown version |
| C9 | Done | `Cleap/Bridge/E5Roles.lean`: a renamed role (`eRd ↦ eRead`) refused naming `eRd`; version 2 of `LossAt` refused naming the known versions; interchanged roles: see F9 |
| E5.5, J11, J12 | Finding: no split | §2 F10 |
| C10 | Done | `scripts/test-checks.sh` §6 runs C1, C3, C4 |
| No statement changed, nothing renamed | Done | `Cleap.Source.Witnesses` keeps the namespace `Cleap.Source.Examples`, so every moved declaration keeps its name |
| Checks | Done | `lake build --wfail`, `lake test`, `check-forbidden`, `check-classical`, `check-compat`, `check-source-deps`, `check-owner-imports`, `test-checks`, `lake exe inventory`, `lake exe coverage`, after merging `main` (PR 186, PR 188). Audit re-pinned (F11) |

## 2. Design findings

**F1. What a generator emits and doesn't record (D29, J1).** One gap, fixed by E5.1b: `T.L.instLifted`, for every lifted type. The lifter records the lifted type's functions and lemmas, not the instance that packages them. It is a definition that computes, so it belongs in `generatedExt`; the fix is one line at the lifter's `recordGenerated` in `Cleap/Meta/Types.lean`. **Proposal E5.1b** (Fable will brief it): add the line, empty `knownUnrecorded`, re-pin the audit, after V9, V10 and the memo of check 1 merge so the re-pins don't collide. Until then C2 is not met for the lifter, and the check fails if the set grows.

**F2. The rule for what isn't recorded (J2).** Written in the header of `Audit/Registration.lean` and exercised by the fixtures, in this order:

- **Recorded**: a row of `recordingTable`, each an extension with the check that reads it: `generatedExt` and `generatedProofExt` (`#audit_generated`), `gateDeclExt` (`#count_gate_audit`). An extension no check reads can't be a row.
- **Types**: an inductive that is the lifted type of a `liftedTypeExt` entry this invocation added, or that name with one of the suffixes `SW`, `AW`, `Approx`, `Legal`, `TY`, or in the same mutual group; not unsafe; and used by a declaration this invocation recorded (computed). Nothing is admitted by prefix.
- **Source**: a `@[logic]` skeleton, when `skeletonExt` gained exactly one entry per `@[logic]` attribute in the command; the fixture shows the skeleton equals the same definition elaborated without the attribute (`#registration_same_source`; mutual definitions are compared together, `e5even` and `e5odd` included). `skeletonExt` is not a row of the table, so code can't be hidden there.
- **Auxiliaries**, each requiring an accounted parent of the right kind: constructor, recursor (and `rec`, `casesOn`, `recOn`, `below`, `brecOn` and their parts), `noConfusion` and `noConfusionType`, matcher (with its `eq_n` and splitter), equation lemma, constructor fact (`injEq`, `inj`, `sizeOf_spec`, `elim`, `ctorIdx`, `toCtorIdx`, `ctorElim`, `ctorElimType`, `_sizeOf_inst`, `_sizeOf_<n>`), compilation (`_sunfold`, `_unsafe_rec` of a definition), internal (`Name.isInternalDetail` and used by an accounted declaration), tactic lemma (`_simp_<n>`: private, this module, a theorem, used by an accounted declaration). The chain must end at a name recorded by this invocation or a type of the second clause.
- **Known**: the pinned set of F1.

Not covered, stated in the rule: term elaborators, tactics and macros of generator modules (none emits declarations today). The audit's and inventory's own modules are excluded from the enumeration; two of their commands are run as `excluded` and add nothing.

**F3. `countGate` is recorded, in a third extension (D29).** The count gate's theorem is built from the user's proof and recorded in `gateDeclExt`, which only `#count_gate_audit` reads. Unlike the other two, **the gate audit doesn't cover every module**: `lake exe coverage` reads `generatedExt` and `generatedProofExt` only. Proposal: coverage reads `gateDeclExt` too, or the gate audit runs once over the main environment like `AuditAll`.

**F4. Proposal against D29: a third record for types.** The lifted inductive types are accounted by rule, not recorded. A `generatedTypeExt`, with G1 widened to "an inductive, not unsafe, whose constructors and recursors are audited through it", would make them a row of the table instead of a clause. Not built (Fable's ruling, item 1).

**F5. The scan on `main` (D42, C6).** One finding, resolved; none now. The owned lifts are `Bool.L` (owner `Cleap.Std.Bool`) and `Prod.L` (owners `Cleap.Std.ProdCore`, `ProdInst`, `ProdBranch`, `Prod`). The first run flagged `Cleap.Bridge.B7Owners.localBits`, a global high-priority `Simulates Bool.L Bool` that step B7's test declares to show that a claim may not select it. B7 called it "a local experiment", but it was exported: a client importing that module would select it, and the selected-instance check would only notice when a claim used it, which is exactly J5's case. It is now a `local instance`; B7's pinned refusal is unchanged. After that: 55 instances of runtime classes on owned lifts in the main environment, all from the owners' modules, and none in any module loaded on its own. The selected-instance check of step B7 stays: the scan says where an instance is declared, the check says which instance a claim used (J5).

**F6. The eleven modules (J7, C7).** E4 called them examples "only because they import one and use nothing of it". That analysis (REPORT-E4 F8) counted references from declarations' types and values. **Eight of the eleven use their example through commands and registrations**, which no constant refers to, and fail to compile without it. On J7, dropping the import is "done for all eleven"; it is done for the three where it compiles, and the disagreement is recorded here.

| Module | Import dropped | Category | Reason |
| --- | --- | --- | --- |
| `PairUnify` | yes (`AtomPairedGen` → `Cleap.Std.Ground`) | **reusable bridge** | The bind guard's rules beside atoms: definitions and theorems, no instance, attribute, registration or command; nothing of the example used |
| `Axioms` | yes (`ExtractTests` → `Extract`, `SourceTrees`) | example | A pin of axioms: a leaf (J7) |
| `B7BindingSearch` | yes (`P6Client` → `Statement`, `Std.ProdInst`, `ProdModel`, `ProdStep`) | example | A census: a leaf (J7) |
| `AxiomsOpen` | no | example | `#print axioms` of `OpenPaired`'s theorems |
| `B6ConflictAB` | no | example | A conflict test: needs both registrations |
| `B6ViewFacts` | no | example | Registers `logic_view` facts of `B6View`'s theorems |
| `B7Evidence` | no | example | `#logic_evidence_census` of `B6ViewAfter`'s and `B5Tests`' registrations |
| `B7Goodness` | no | example | Checks goodness of a query of the example |
| `LawsDiamond` | no | example | A conflict test on `B5Tests`' registrations |
| `PairGenPins` | no | example | Pins of `S5Guard`'s and `LetFuelCall`'s generated pairing |
| `SlotSurvivor` | no | example | Slot survival on `B5Tests`' registrations |

One is reusable, by inspection of its declarations, instances, attributes and commands; the generator's closure ratchet (`PairRouteClient`) did not change because nothing in the library imports it yet.

**F7. `Cleap.Source.Examples` (J8).** The brief says two declarations are used by the library; there are five, used by library modules of the source and the bridge: `v0` (`PairObs`, `Unknowns`, `SourceTrees`, `PairRecRules`), `same` (`SourceTrees`), `e5_obs` (`PairObs`), `e1` and `e1_obs` (`PairSource`). They moved, with `e5` and two private lemmas their proofs need, to `Cleap/Source/Witnesses.lean` (source; namespace kept, so no name changed; listed as migrated in `check-classical.sh`). `Cleap.Source.Examples` imports it and is now an example; the generator's closure lists `Witnesses` instead of `Examples` (pinned in `PairRouteClient`). One example module (`Cleap.Bridge.Paired`) used the rest through the library's import and now imports `Cleap.Source.Examples` itself.

**F8. The excepted edge (J9).** None exists; nothing to report.

**F9. Interchanged roles (J10, C9).** **The decoder can't detect them, and no decoder by name can.** A binder name is a position of the head: `LossAt t₂ t₁ out w` is read as `eSup := t₂`, `eRd := t₁`, which is exactly what that proposition says. Interchanging two roles of one type is a different proposition, not a misreading. It is detected where the roles also come from elsewhere: a view fact is rebuilt from the registered laws' `eSup` and `eRd` and compared definitionally, and the interchanged statement is not equal (pinned: `equal false`) unless the two terms are definitionally equal, when the interchange is harmless because it is the same proposition (`equal true`). The bound's probe stays a provenance policy beside this comparison, as J10 says.

**F10. Jobs (J11, J12).** One job fits the budget. After the CI thread's memo of check 1 (PR 188), `AuditAll` takes 34 s in CI and about 47 s locally, against the 5-minute budget, enforced by the command's heartbeat limit (1,500,000, about three times the need). No split, so no jobs derived from the inventory and no Lake targets along it; the lakefile can't read the inventory anyway (TOML), and a second hand list is not added.

**F11. Re-pin.** `AuditAll` now also imports `Cleap.Bridge.E5Registration`, whose fixtures generate declarations; the coverage check required it. After merging `main` with V9 and V10, the pin moves from 1936 declarations and 6244 proofs to 2016 and 6485 (80 declarations and 241 proofs from the fixtures); all pass. Step E4's boundary comparison (`E4Boundary`, C8 of TASK-E4) is re-pinned for the same reason and because `PairUnify` is now library: old rule 10771 visited, new 13599, dropped 589 (448 on `main`), added 3417 as on `main`; no well-founded recursion under either rule.

## 3. What the rename needs that this step provides

The rename (out of scope) compares client types, selected instances, axioms and claims under a map. This step adds three facilities it can use: the registration check gives, per entry point, every name a generator emits, so the map's domain for generated names is computed, not guessed; the owner scan lists every instance on an owned lift with its module, so "selected instances compared under the map" has a complete list on both sides; and statements are now read entirely by role name and version, so a renamed binder is a new version with its own table, never a silent misreading. The generator's literal names (`Cleap.Meta.*` references to library constants) are not enumerated by anything here; the rename still needs that list.

## 4. Proposals for `doc/DESIGN.md`

1. D29: add "registration is tested per entry point, with a written rule for Lean's auxiliaries; a generator added later without a fixture fails". Add the table of recording extensions and the checks that read them.
2. D29: coverage of `gateDeclExt` (F3); `generatedTypeExt` (F4).
3. D42: the owner scan beside the selected-instance check, and J6's union over environments.
4. D32: "a module uses an example through commands and registrations, not only constants" (F6); the five library uses of the old `Cleap.Source.Examples` (F7).
5. D32/Y6: interchanged roles are not a decoding fault; they are caught by rebuilding from independent roles (F9).
