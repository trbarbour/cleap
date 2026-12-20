# Report: step P17 (parameter hypotheses where a group needs them; key facts kept local)

20 December 2026 · brief: `doc/TASK-P17.md` · design: `doc/DESIGN.md` Q24, D29, L19 · code: `Cleap/Meta/Keys.lean` (`KeysForm`, `KeysRecord`, `keysFormExt`, `tagReason`, `emitKeys`, `argKeys`/`argKeysExt`, `keysGroup` mode `.captured`, `fixedFrameCont?`, section "The programs without keys, classified": `KeysFact`, `keysFacts`, `keysClassify`, `keysPinTable`, `keysChainGaps`, `#logic_keys_inventory … local`), `KicsLean/KeyShape.lean` (`FrameExt.comp`, `KeyS.of_occupied`), `Audit/Coverage.lean` (keys family, `--pin-root`) · tests: `Cleap/Bridge/P17Tests.lean`, fixture `Cleap/Tests/P17Fault.lean`, `Cleap/Bridge/P15Inventory.lean`, `scripts/test-checks.sh` §12 · trace: TRACE P17 (`doc/trace/P17.md`) · review during the step: Fable (`/mnt/project-files/p17/fable-ruling.md`, no escalation)

**Status: P17.1 to P17.3 complete.**

> **The form is recorded, the captured parameter has a rule, and the inventory is local.** Each generated key proof now says which statement succeeded and whether it used a frame extension. A group whose function parameter is needed after a sharing step gets keys by carrying that parameter's hypothesis over future frames inside the group (`rf`), tried only when the two older forms fail. The global pinned inventory is gone: each module pins its own facts in `Audit/pins/keys/`, and the coverage tool recomputes the dependents and prints the totals.

No `u.L.keys`, `q.keyCons`, plain `f.L.keys` or `u.G.keys` statement of a program that had keys changed: the generated pins of every module but the new test module are unchanged. `doc/DESIGN.md` not edited.

## 1. Findings first (measured on `main` aea65ef plus this branch)

1. **Only one program uses a frame extension, and it exists only under a test option.** Of the 61 groups in the future-frame form, only `P16Tests.rec1Last` (recursive call shared last, `cleap.test.keysRecursiveLast`) uses `FrameExt.of_ext`; the other 60 use the quantifier only at `FrameExt.refl` (*unused*, not *vacuous*: Fable's distinction, below). P16's 20 gained programs came from the unused-region fix and recursive calls as origins (REPORT-P16 §2 lists them that way), not from the future-frame quantifier.
2. **The 66 fallbacks.** 65 fail the future form at the same place, the fuel wrapper: a match unit's knot `fun x => u.L n c x` captures the match continuation `c`, so the knot's hypothesis over future frames needs `c` at every extension, and `u.L.keys` gives `c` only at its frame. Nothing inside these groups uses `c` after a sharing step; the fallback proves them. The 66th is P16's injected `e5aInj`. They stay on the fallback (S4).
3. **P17.2 is built ahead of demand.** No program outside the fixtures needs the captured form. The lifter passes a function parameter of a recursive function through the knot as an explicit argument (`k s p x`), which had no hypothesis at all ("continuation argument type `Supply → N.L → N.L` has no key lemmas"); a parameter truly captured by a knot arises only for match continuations, where no body uses it after sharing (measured, not proved).
4. **A misdiagnosis fixed (F4).** `fixedFrameCont?` took a frame value's own hypothesis (`KeyS σ K ⊥ p`) for a continuation's, so a function whose continuation lambda needed sharing inside it was reported as "`b2` is used after a sharing step". It now looks only at functions' hypotheses. Such a program is "the walk fails": the walk never shares inside a lambda (proposal 2). No program of the corpus was affected.

## 2. Criteria, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| P17.1, S1 | Done. `keysFormExt`: form, `extended` (`FrameExt.of_ext`/`.trans`/`.comp` in the proof), `earlier` (the reasons of the forms tried first, so a fault or limit there isn't masked) | `P17Tests` P17.1: `rec1Last` used, `e5aGen` unused, `useRf` fixed, `e5aInj` fallback with the injected fault kept |
| S1, vacuous | Done as a lemma: `KeyS.of_occupied`, a frame occupying the region makes `KeyS` true of every term. Not a per-program fact (Fable) | `KicsLean/KeyShape.lean`; example in `P17Tests` |
| S2, T3 | Done. `tagReason` prefixes the reason where it is caught: `resource limit: ` (heartbeats, recursion depth), `key generator fault: ` (a kernel rejection, an injected failure, a broken invariant); `keysGapLocal` tests these first. Checked: a heartbeat exception does reach `Atomic.attempt`'s `catch` | `lim` (`P17Tests`, `cleap.test.keysMaxHeartbeats`), `flt` (`Cleap/Tests/P17Fault.lean`, a fixture, because the coverage check fails on a fault elsewhere) |
| P17.2, S3, G1 | Done. Attempt order: future frames, fallback, then (only for a group with a function parameter) captured. Captured: the unit's function parameters and the knot's function arguments carry `∀ K', FrameExt K₀ K' → …`; the fuel wrapper is stated the same way. `FrameExt.comp` lets the walk give a parameter's hypothesis to a call at a later frame | `rf` (G1, `rf.L.keys` stated in `P17Tests`), `rfr` |
| S3, caller check | Done. A caller of a captured-form group whose walk fails gets a reason in the fixed-parameter class: "… a caller of `rf.L` cannot give its captured parameter's hypothesis over future frames"; any other reason (a callee without keys, a fault) is kept | `useRf` (lambda: keys), `wrap` (its own parameter: none), `useBoth` (stays dependent) |
| S4, T1 | Done. `m6.M1` stays fallback, `G.keys` without `FrameExt`; `stronger_unavailable` (via P16's `kQ`) | `P17Tests` |
| S5, T2 | Done. `free_region_substantive` (the region `under [5]` free at the extension by `gA`, where `kQ_not_general` bites), `rfr` and `rfrLast` (both discovery orders, `f` after `y` and `add y y`) | `P17Tests` |
| Retry (E9) | Done. A failure injected into `rfInj.keysCaptured` leaves nothing and is recorded as a generator fault (a fault or limit in any attempt wins over the fallback's ordinary reason); the attempt run again under the same names succeeds | `Cleap/Tests/P17Fault.lean` |
| P17.3, S6, S7 | Done. Per module `Audit/pins/keys/M.pin`, one line per local fact; dependents recomputed by `lake exe coverage`, which fails count-free on a chain ending at no local fact and on a generator fault (also one an earlier attempt met before a later attempt succeeded, kept in the record's `earlier`, unless a test injected it, as for `P16Tests.e5aInj`), and prints the table and the forms | `Audit/Coverage.lean`; `P15Inventory` (verdict only) |
| T4 | Done, pure: the caller's class follows the callee's fact; the caller module's pin is the same text | `P17Tests` T4 |
| T5 | Done: a hermetic scripted merge | `scripts/test-checks.sh` §12 |
| T6 | `P15Tests` builds unchanged | build |
| Acceptance 1 | No client statement changed (generated pins of other modules unchanged) | `lake exe coverage` |
| Acceptance 2 | No compared text states the number of programs without keys: `P15Inventory`'s table removed, `E5Registration` pins its local facts (none) | build |
| Acceptance 3 | A doctored keys pin with a wrong reason fails coverage, named | `scripts/test-checks.sh` §12 |

## 3. The classes after the change, with causes (S8; printed by `lake exe coverage`, not pinned)

| | `main` aea65ef | after |
| --- | --- | --- |
| all | 195 | 198 |
| inapplicable | 87 | 87 |
| missing proof | 67 (with other evidence 9, none 58) | 69 (11, 58) |
| dependent | 41 | 42 |

Causes of the change: three fixtures added, all in `P17Tests`: `lim` (a resource limit), `wrap` (a continuation hypothesis at a fixed frame) and `useBoth` (dependent on `lim`). The fixture module `P17Fault` (two generator faults) is outside the main environment. The new programs with keys (`rf`, `useRf`, `rfr`, `rfrLast`, form captured or fixed) were never in the inventory. No existing program gained or lost keys. These numbers say nothing about how many programs needed a rule; K4 stays open.

Forms after the change: fixed frame 518, future frames 61 (1 using an extension), fallback 66, captured 3 (all using one).

## 4. Deviations and choices

1. `Cleap/Bridge/E5Registration.lean` is outside the brief's edit list: its registration fixture now runs `#logic_keys_inventory "E5" local` (the module's own facts, none) instead of pinning totals over its imports. Fable permitted it. `doc/CHECKS.md` rule 2 gains one sentence on the keys family; `Audit/Inventory.lean`, `AuditAll`, `CleapTests` list the new modules.
2. Pinned causes carry no module (the file is the module); the printed table adds ", in `M`" to walk failures.
3. The fuel wrapper of a captured-form group is stated with the future-frame premise; deriving the fixed statement (possible where the parameter takes no keyed argument, `KeyS.ext_mono`) is not done, since no captured-form program has such a parameter.
4. The new attempt labels (`f.keys`, `u.keysFallback`, `u.keysCaptured`) are `injectFailureAt` labels, not checkpoints of E9's `injectionPoints` list, which records `injectAt` checkpoints per entry point; they are tested in `P17Tests`/`P17Fault` instead.
5. T4 caveat: a caller that, once its callee gains keys, fails for a reason of its own does change its module's pin; that is a legitimate footprint.

## 5. Proposals for the design

1. **L19:** record the captured form and its precondition (both older forms fail, a function parameter), the caller check, and that no corpus program needs it yet.
2. **The walk shares inside a lambda** (finding 4): a continuation lambda whose body passes guarded values into calls needs sharing under the continuation's binders; today such a program is "the walk fails". `KeyS.frame_mono` is the lemma that would carry frame values a caller's lambda captures into a later frame, which the caller check now names as a limit.
3. **Q24:** add "a resource limit" and "a generator fault" as named causes beside the fixed-parameter limit; a fault fails the coverage check outside fixtures.
