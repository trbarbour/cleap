# Report: step P18 (why a program has no keys: typed reasons)

20 December 2026 · brief: `doc/TASK-P18.md` · design: `doc/DESIGN.md` Q24, L19 · code: `Cleap/Meta/Keys.lean` (section "Typed reasons": `KeysReason` and its sub-types, `encodeWith`/`decode?`, `KeysRecord` with `attempts`; `keysCallees`, `addKeysTheorem`, `keysWalk`, `classifyAttempt`, `emitKeys`; the classification section now typed), `Cleap/Meta/MonoTac.lean` (`WalkStuck`, `keysStuckRef`: deviation), `KicsLean/KeyShape.lean` (`KeyS.of_occupied_ext`), `Audit/Coverage.lean` (typed records), `Audit/Inventory.lean` (`stepTestModules`) · tests: `Cleap/Bridge/P18Tests.lean`, fixture `Cleap/Tests/P17Fault.lean` (`unx`), P15–P17 tests updated · trace: TRACE P18 (`doc/trace/P18.md`) · review during the step: Fable (`/mnt/project-files/p18/fable-ruling.md` and its addendum, no escalation)

**Status: P18.1 to P18.3 complete. P18.4 not started: no client exists.**

> **Reasons are values.** A missing key proof now records a `KeysReason`, constructed where the failure happens and carried to the catch site inside the exception's message as a tag. Classes, pinned causes and display messages are computed from it. Every attempt is kept in the record with its outcome, and the record says which form succeeded, what a public caller owes and whether the proof used a frame extension. No program changed class: the totals are those of P17 (198 = 87 + 69 + 42), and only ten pinned causes changed wording, each in its P17 category.

## 1. Findings first

1. **The type of reasons** (G1). `KeysReason` has nine constructors: `noSupply` (inapplicable), `callee c` (dependent), `noKeyLemmas ty`, `walk construct`, `fixedFrame f`, `callerOfCaptured c construct`, `incomplete`, `limit kind`, `fault kind`. Sub-types: `KeysType` (`head n`, `typeParam`, `pairWithPairField`, `pairOfUnkeyed`, read off the type `Expr`), `KeysConstruct` (`localApp`, `const n`, `other`), `KeysLimit` (`heartbeats`, `recDepth`, by Lean's own tags), `KeysFault` (`injected`, `unexpected`). Every value is reached (T1). P17's "a query's premise" and a kernel-fault kind were dropped: neither had a reachable construction site (Fable's D1.3); a kernel rejection is now an `unexpected` fault.
2. **Closed world.** An untagged error inside a key attempt is a generator fault. On the whole corpus this moved nothing: every pin kept its class and its P17 cause category, and no program moved to `fault` or `limit` (Fable's acceptance test for D2).
3. **No client for G6.** The eight walk failures record these constructs: `e5twice`, `twiceF`, `AtomSurface.twice` (and `wrap`'s inner walk) stop at an application of a local; `gChoice` at `Prod.L.fstP`; `e1p.M1` and `e1p.M1.A2` at `e1p.M1.A2.G`; `sharedAtom` at `KicsLean.ensure.L`; `y9` at `Cleap.choice2` (a choice of lambdas applied twice, not sharing inside a body). None is a lambda with a producer inside, so P18 ends at P18.3. P17's proposal ("the walk never shares inside a lambda") stays on record.
4. **There is no "nothing owed" group.** Every group statement quantifies each unit's own knot `k` over future frames, so every one of the 61 future-form groups has at least one such hypothesis (tested). The 14 with two are mutual pairs (two knots), not groups with a further continuation. The knot hypothesis is internal: the group's own fuel wrapper discharges it, and the public obligation of a future-form group is all at the fixed frame (G4). So the record has two generalisation values, `extended` (only `rec1Last`) and `unused` (the other 60) (Fable's addendum F1).
5. **Vacuous is a fact of a call site.** `KeyS.of_occupied_ext`: a frame occupying a key of the region keeps it in every extension, so the whole future-frame obligation holds of any term. `vacuous_call` discharges `rec1`'s obligation with a continuation that fails at a free region (`bad_fails_free`). It is not a field of a record, which can't know the caller's frame.

## 2. Criteria, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| P18.1, G1 | Done | `KeysReason` and its sub-types; round trip over every constructor (`#guard` in `Keys.lean`) |
| T1 | Done | `P18Tests` T1: corpus kinds from the records; `incomplete` (`addKeysTheorem` with `skip`), recursion limit (`throwMaxRecDepthAt` through `Atomic.attempt`), `walk.other` (`WalkStuck.of`) at their sites; `P17Fault`: `flt` (injected), `unx` (unexpected, the checkpoint `"keys"` inside the attempt) |
| Dependent class recomputed | Done, unchanged | `keysClassify` from typed facts; `P17Tests` T4 |
| P18.2, G2, T2 | Done | `KeysRecord.attempts`; `e5aInj`: future (injected fault), then fallback (success) |
| P18.3, G3, T3 | Done | `obligation`, `futureHyps`, `extended`, `generalisation`; `rec1Last` extended, `e5aGen` and `isEven` unused; `vacuous_call` |
| G4 | Done | public obligation of `e5aGen` fixed, of `rf` (captured) future |
| G5 | Done | `stepTestModules`; the table counts fixtures apart and marks their rows; P17's three gaps marked, the older corpus's walk failures not |
| G6, H1, T4 | Not reached (no client, finding 3) | |
| T5 | Done | `P15Tests` unchanged; `twinOne`, `twinTwo` keys present |
| Acceptance 1 | Done | `lake exe coverage --repin`: only keys pins changed, generated and type pins unchanged |
| Acceptance 2 | Done | no checked-in total |
| Acceptance 3 | Done | no test matches a reason's text: tests match constructors; `tagReason`, `isGeneratorFault`, `isResourceLimit`, `isFixedFrameLimit`, `keysCallee?`, `keysTypeCause?` removed |

## 3. Pins after the change

Ten pinned causes changed wording, all in modules that already had a keys pin: the eight walk failures now name their construct ("the walk fails at an application of a local", "… at `Prod.L.fstP`", …), the two fixed-frame facts say which kind ("used after a sharing step", "a caller of `rf.L`; …"), and `lim` says which limit ("heartbeats"). A local's name is kept out of the cause because it is the generator's intro name (`b2`), and is in the message.

Forms (printed, not pinned): fixed frame 561, future frames 61 (1 using an extension), fallback 66, captured 3, query 425. Earlier attempts: one injected fault (`e5aInj`), no other fault, no limit.

## 4. Deviations and choices

1. `Cleap/Meta/MonoTac.lean` is outside the brief's edit list: the walk records the construct where it gave up (a ref, a classifier and one call, mode `keys` only; Fable's D3).
2. `Audit/Inventory.lean` gains `stepTestModules`, the one list of step-test modules (Fable's D7); `Audit/InventoryExamples.lean` lists `P18Tests`.
3. Duplication to consolidate later: `keysCallees` copies `predCallees`, `addKeysTheorem` copies `addTheorem`, `keysWalk` copies `runWalk`'s setup, so the reason is typed where it arises.
4. A throw site leaves the reason's `detail` empty; the catch site renders the message once and fills it in, so a walk failure caught and retried inside the generator costs no rendering. The message a user sees is the throw site's own, in their naming context.
5. `noKeysExt` stays as display text, written from the record; nothing classifies from it, and a test checks it has an entry exactly for the failed records.
6. `q.keyCons` has a record too, form `query`.

## 5. Proposals for the design

1. **Q24:** replace "failures are to be classified by typed reasons at their source" by the built fact, and record that no group can owe nothing over future frames (finding 4).
2. Type the reasons of the other connections (`mono`, `legal`, `good`, `typed`) the same way, then remove the three copies of §4.3.
3. The walk failure's construct could name the source binder rather than the intro name, if the lifter recorded the map.
