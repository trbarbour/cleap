# Report: step E9 (the new elaborators: registration, rollback, and what a client sees)

20 December 2026 · brief: `doc/TASK-E9.md` · design: `doc/DESIGN.md` D29, D42 · code: `Audit/Registration.lean` (the enumeration's scope), `Cleap/Meta/Atomic.lean` (two test hooks), `Cleap/Meta/PairTarget.lean` and `Cleap/Bridge/GraphGen.lean` (the hooks called by the two shared emitters; the auxiliary check), `Cleap/Meta/Capability.lean` (`statementDiff`), `Cleap/Bridge/E8Rollback.lean` (injection points, single-declaration generators) · tests: `Cleap/Bridge/E9Tests.lean` (new), `Cleap/Bridge/G4Query.lean` (the pair elaborators' rollback checks), `Cleap/Bridge/E5Registration.lean` (three more rollback checks), `scripts/test-checks.sh` §6 and §10 · checks: `doc/CHECKS.md` CR1, CA1, CT2 · trace: `doc/TRACE.md` §127

**Status: complete.** All six parts are done, with every test of the brief. No generator emits anything new on success, so the pins of generated code did not move: `Cleap/Bridge/AuditAll.lean` is unchanged, and `lake exe coverage` gives the counts of `main`:

```
decl 2374 expected / 2374 examined / 2374 met, proof 8181 expected / 8181 examined / 8181 met,
gate 6 expected / 6 examined / 6 met (by the job's pinned output), type 72 expected / 72 examined / 72 met
```

The pins that moved are messages: four refusals that now say why their statements can't be compared part by part (E9.5), and the enumeration (41 to 46 entry points), which moved from `E5Registration` to `E9Tests`. The exception list is still empty (R9).

## 1. Parts and tests

| Item | Status | Evidence |
| --- | --- | --- |
| E9.1 | Done | `exampleGeneratorModules` (`Cleap.Meta.PairEnvEmit`, `Cleap.Bridge.GraphGenPair`) joins the enumeration's module set, so five entry points are added: `#logic_pair_source`, `#logic_pair_shape`, and the pair route of the three graph requests. `#registration_scope` fails on any imported module of `Cleap.Meta`, or `Cleap.Bridge.*Gen*` module, that declares an entry point and is in neither list (criterion 1 as a check, not a reading). `#registration_complete` now runs in `E9Tests`, which imports every fixture (46 entry points, all with a passing fixture). `#logic_pair_shape` got its fixture there (it emits nothing). |
| T1 | Done | `E9Tests`: a fresh pair query, `#logic_pair_source` under `cleap.test.dropRecord` naming its `qt.sourceA`. The real emitter adds the theorem and skips its record (`Atomic.recordable`, consulted by `addGenTheorem`), and the registration check fails with `REMAINDER …qt.sourceA`. The same request without the hook passes (recorded 2). Both run in a dry block. |
| E9.2, W2 | Done | `cleap.test.injectAt = "p"` injects at the generator's checkpoint `p` (`Atomic.checkpoint`). The two shared emitters call `checkpoint "decl"` after each declaration is added and recorded (`addGenTheorem`, `GraphGen.addGenDef`), and `addGenDef` calls `checkpoint "bundle"` after a bundle. The injection is the first time the point is reached, so `"decl"` is after the first declaration and `"bundle"` after the first bundle (`q.env`). `#e8_rollback k E at "p" in cmd` runs E8's five absences with it. `injectionPoints` lists what each pair elaborator owes, and `#e9_injection_complete` checks it. |
| T2 | Done | `G4Query`, before each registration fixture (the retry): `#logic_pair_source` at `"decl"`; the graph request after its work, at `"decl"`, at `"bundle"`; soundness and coverage after their work and at `"decl"`. Only the first request emits bundles: its two successors and the source emitter emit theorems only. All leave nothing, and each retry adds the request's declarations (2, 8, 3, 3). `#e8_rollback_complete` (16 + 3 generators) and `#e9_injection_complete` (5 points in 4 generators) pass in `E9Tests`. |
| E9.3, W3 | Done | `#client_expect q [lines]` in `E9Tests`, a module that imports the generating modules (`B8Client`, `G4Query`). The view is one line per item: each surviving claim, as slot, theorem, registering command and a hash of the statement; each instance the claims' statements use, with the module that provides it; each declaration generated for `q`, with its command. It is compared with the expected lines as sets of strings. Pinned for `P11Query.qa` (29 lines) and `G4Query.qp` (27). |
| T3 | Done | Two mutants of `qa`'s 29 lines, each with 29 lines: the slot `sound` holding `qa.covered`, and `instFaithfulProd` from `Cleap.Std.ProdInst`. Both fail and name the line: "29 lines seen, 29 expected; they differ by name". |
| T4, W4 | Done | `E9Tests`. The claims request on `e5s` with a failure injected in the emission of `sound`: `certified` and `covered` are committed, `sound` is rolled back, `correct` is absent. `#logic_claims` then shows exactly that: certified and covered proved and registered, sound unsupported, only their literal conjunction derived. For a graph request whose prerequisite was rolled back, a fresh pair's first request fails after its first bundle. `#logic_graph_sound` is refused for want of it, and `#logic_claims` and the client view show the source theorem only. |
| E9.4, W5 | Done | `scripts/test-checks.sh` §10 fails on a `set_option`, a `.set` or a raw name of a `cleap.test.*` option or of `logic.pairSource.mutantDropCancelled` in a code line of a file outside the listed fixtures. The declaring module `Atomic` is on the list because it clears `injectFailure` for the inner work. The check also fails on a `register_option` of one outside its declaring module. Declarations and reads stay free. CHECKS.md CT2 says that this is a guard against accidents and no proof about clients, and that a mutant still goes through ordinary proof checking. |
| T5 | Done | §10's self-test: a copy of `E8Tests`' injection line at `Cleap/Meta/Leak.lean` is caught, and so is the mutant option. A commented-out setting is not caught. |
| E9.5, W6 | Done | `statementDiff` returns `Except StmtMismatch …`: `heads got want`, `arity head got want` or `noHead`. When the parts can't be compared, `statementDiffLines` says which case it is and shows the theorem's whole type, and the callers already show the whole statement rebuilt. Instance arguments are still read from the theorem's type, and no metadata was added. |
| T6 | Done | `E9Tests`: `1 ≤ 2` against `1 < 2` ("different heads: `LE.le` …, `LT.lt` …"), and `Nat.add 1` against `Nat.add 1 2` ("… to different numbers of arguments: 1 …, 2 …"). Four refusals in `CapabilityFixtures` and `ClaimsTypingTests` (`SourceLevelRaw` against `SourceLevel`) now carry the line. |
| E9.6, W7 | Done | At emission, `checkNoOrphanMatcher` (in `PairTarget`, called by `addGenTheorem` and `GraphGen.addGenDef`) refuses a type or value that uses a matcher of this module belonging to no declaration. That is what `let ⟨..⟩ := ..` or `match` in a generated term creates, since generators elaborate outside any declaration. It covers every theorem of the pairing, target, claims, source and graph commands, and every graph definition. A test in `E9Tests` shows the refusal. Step E5's environment check covers the fixtures of all 46 entry points, the five new ones included. |
| T7 | Done | §4 |

## 2. Criterion 1: every command that emits a declaration, with its two tests

Registration fixture is `#registration_check` and rollback is `#e8_rollback`. Commands that emit nothing are left out; their fixtures pin `recorded 0` and no gained declaration. These are the seven attributes other than `logic_narrowing`, the inspection commands, the keys, legality, typing, alternatives and tier commands, `#logic_pairing_q`, `#logic_pair_shape`, and the count gate's audit and report.

| Entry point | Emits | Registration | Rollback |
| --- | --- | --- | --- |
| deriving `Cleap.Lifted` | the lifted group, predicates, instances, lemmas | `E5Registration` (4 fixtures) | `E5Registration` |
| `elabLogicDef` (`@[logic] def`) | skeleton, lift, evidence | `E5Registration` (2) | `E5Registration` |
| `elabLogicMutual` | a mutual group of the above | `E5Registration` | `E5Registration` |
| attribute `logic_narrowing` | tier 1 lift and evidence | `E5Registration` | `E5Registration` |
| `elabLogicPairing`, `…Snd`, `…CmpF` | `q.T`, `q.toRef_eq`, `q.cmpF`/`q.snd` | `E5Registration` | `E5Registration` |
| `#logic_target` | `q.T`, `q.toRef_eq` | `E5Registration` | `E5Registration` |
| `elabLogicDeriveClaims` | the claims, `q.natOnly`, `q.noAtom` | `E5Registration`, `B8Client` | `E5Registration` |
| `GraphGen.elabLogicGraph`, `…Sound`, `…Covers` | graph, closed halves | `E5Registration` (5) | `E5Registration` |
| `PairEnvEmit.elabLogicPairSource` | `q.guard_shape`, `q.sourceA` (or `q.source`) | `B8Client`; T1 in `E9Tests` | `E8Tests` (after its work); `G4Query` (`"decl"`) |
| `GraphGenPair.elabLogicGraphPair` | `q.sel` … `q.pubTyped`, bundles `q.env`, `q.graph` | `G4Query` | `G4Query` (after its work, `"decl"`, `"bundle"`) |
| `GraphGenPair.elabLogicGraphSoundPair` | `q.graphSound`, `q.soundAt`, `q.soundOfGraph` | `G4Query` | `G4Query` (after its work, `"decl"`) |
| `GraphGenPair.elabLogicGraphCoversPair` | `q.graphCovers`, `q.coversAt`, `q.coveredOfGraph` | `G4Query` | `G4Query` (after its work, `"decl"`) |
| `#logic_witness` | the admissibility witness | `E5Registration` | `E5Registration` (new) |
| `#logic_rec_supply` | `f.recSupply` | `E5Registration` | `E5Registration` (new) |
| `elabCountGate` (`count_gate`) | `q.countGate` | `E5Registration` | `E5Registration` (new) |

## 3. Findings

**F1. Nothing was left behind.** Every new injection point passes: after the first declaration, after a bundle, and after the work. No elaborator left a declaration, a recovery axiom or an extension entry, and every retry under the same names succeeded. That is what E8's single wrapper predicts, since each checkpoint failure is an exception inside `atomically`.

**F2. Three generators had no rollback test.** E8.1 listed generators that emit *several* declarations. `#logic_witness`, `#logic_rec_supply` and `count_gate` emit one each and register it, and they had a registration fixture but no rollback check. W1 asks both of every elaborator, so they now have both (`singleDeclarationGenerators`, counted by `#e8_rollback_complete`).

**F3. W3 found no difference that counts had hidden.** The real client views match their pins. The mutants show that a check by name catches what a check by count passes. The rollback check still compares each extension's exported entries by count (CHECKS.md CA1 says so). A rollback restores the whole `Environment` value, so a changed entry there would need a bug in the wrapper itself. The client view is where contents are compared.

**F4. `#registration_complete` had to move.** With the example generator modules in the enumeration, the check needs their fixtures in scope (`B8Client`, `G4Query`), which `E5Registration` doesn't import. It now runs in `E9Tests`, and the C3 self-tests build a scratch copy with those imports.

## 4. T7: time and memory

Local, 4 cores, `lake env lean` per module (seconds, peak RSS). "Before" is `main`'s version of the file, elaborated against this branch's library.

| Module or command | Before | After |
| --- | --- | --- |
| `Cleap.Bridge.G4Query` | 4.8 s, 1.50 GB | 9.6 s, 1.50 GB (eight rollback checks; each runs a request twice) |
| `Cleap.Bridge.E5Registration` | 19.6 s, 1.74 GB | 19.5 s, 1.74 GB (three rollback checks added, enumeration moved out) |
| `Cleap.Bridge.E8Tests` | 2.6 s | 1.6 s |
| `Cleap.Bridge.E9Tests` | (new) | 3.1 s, 1.49 GB |
| `lake test` (the audit) | unchanged code | 8.6 s, 1.49 GB |
| `Cleap.Bridge.AuditAll` | unchanged file and counts | 84 s, 1.49 GB |
| `scripts/test-checks.sh` | | 3 min 42 s (§10 adds under a second; §6's scratch copies now import two more modules) |

## 5. Choices and disagreements with the brief

1. **Test hooks outside the brief's file list.** W2 puts the injection inside a generator, and T1 needs a declaration left unrecorded by the real emitter. Neither can be done from the fixtures alone. So `Atomic` gained `checkpoint` and `recordable` with two options, and the two shared emitters call them (`PairTarget.addGenTheorem`, `GraphGen.addGenDef`). Off by default, they change nothing on success. The alternative was a synthetic copy of the emitter, which would test the copy.
2. **"The provider it sees"** is read two ways, and both are checked: the command that registered each claim, and the module that provides each instance the claims' statements use.
3. **A claim's contents** are the theorem's name and a hash of its statement (`hash` of the `Expr`). A pin that moves when a statement changes is the intended behaviour.
4. **W7 at emission, not over syntax.** A check of the elaborated terms catches every syntax that makes a matcher, `fun ⟨..⟩` included. A text check of quotations would see only what it is written to find.

## 6. Proposals for `doc/DESIGN.md`

1. D29: registration and rollback are owed by every command that emits a declaration, not only those emitting several (F2). The injection points inside a generator are part of its rollback test where it registers a bundle.
2. D29: an enumeration of generator entry points states its module scope as a check (`#registration_scope`), not as a reading of the inventory, since a generator module can be classified as an example.
