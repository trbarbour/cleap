# Report on step I9: library membership made local; the audit's checks off the generators' path

21 December 2026 · Claude, for Timothy Barbour · Brief `doc/TASK-I9.md` (Fable's PR 277) · Fable's rulings: `/mnt/project-files/i9/fable-ruling.md` (with an addendum on the figures)

## 1. The figures first: the gain is much smaller than PLAN predicted

`doc/integration/PLAN.md` (item 5) predicted that with both changes the landings since 20 December with a rebuild set of at least 250 modules would fall from 18 to 13, and the median rebuild set from 360 to 77 (stated as an upper estimate). Measured with `scripts/rebuild-sets.py` (L7), each landing's own import graph with I9's two changes applied:

| Landings | Median rebuild set, before → after | At least 250 modules, before → after |
| --- | --- | --- |
| 43 code landings since 20 December (00:00 UTC) | 317 → 294 | 25 → 23 |
| 50 code landings since 18 December (00:00 UTC) | 296 → 210.5 | 28 → 25 |

**Cause.** A landing that lists a new library module almost always also edits another module near the root. Of the 22 landings still at 250 or more since 18 December (three more changed the build configuration and rebuild everything), the touched module with the largest closure is `KicsLean.KeyShape` (5), `Cleap.Meta.CaseTree` (4), `Cleap.Meta.Audit` (4: hunks in `AuditState` and the axiom walk's memo, which stay with the generators' part), `Cleap.Meta.Connect` (2), `Cleap.Meta.Ext` (2), others once.

**Note on the windows.** `git log --since` fills a bare date with the current time of day; the script now pins a bare date to midnight UTC, so the figures don't move with the clock (an earlier run gave 346 → 311 over 26 landings).

**What it changes.** The later rebuild-set items of PLAN are worth less than its estimate implies, since no single module's removal moves many landings (section 5).

**Limits of the method.** A counterfactual on the static graph, not a build: only modules under `Audit/` import the list, and each importer of `Cleap.Meta.Audit` that imports `Cleap.Meta.AuditChecks` today is moved to it (one that no longer exists moves too, unless it is under `Cleap/Meta/`). An edit of `Cleap/Meta/Audit.lean` is mapped hunk by hunk to the part that now holds the declaration it was in; a hunk outside every declaration counts as the generators' part. PLAN's own estimate assumed every edit of the audit was to the checks.

**What the step does deliver** (measured by building, T1 and T4):

| Change | Modules rebuilt before I9 | After I9 |
| --- | --- | --- |
| T1: add a library module (module, list entry, `lake exe inventory --write`) | 365 (on `bcbfa53`) | 34: the module, six `Audit/*` modules, and 27 test modules downstream of `Audit.Registration`, `Audit.Types` and `Audit.Contract` |
| T4: a change to a structural check's memo (`structuralViolationsM`) | 377 (downstream of `Cleap.Meta.Audit`) | 131, none a library module but `Cleap.Meta.AuditChecks`; no generator client |

T1 is larger than the brief's "the new module, the leaf list and the audit's aggregate": three tooling modules that tests import read the list. `Audit.Registration`'s completeness check must see generator modules that the registration fixtures don't import, so it needs the list; `Audit.Types` and `Audit.Contract` use it for policy. Their test importers rebuild. Reading facts from the environment where the list isn't needed would shrink this; not done (section 6). The new module here had no generated declaration, so the audit's aggregate import file didn't change; one with generated content also rebuilds `Cleap.Bridge.AuditAll`.

## 2. What was built

- **I9.1, the fact (L1).** `Cleap/Category.lean`, a leaf importing only `Lean.Elab.Command`: the categories, a persistent extension of (module, category), the command `library_module c`, and two readers, `categoryOf? env m` and `librarySetOf env`, built once at import (L4). A generator or bridge module states `library_module generator`/`bridge` after its imports (15 of them needed `import Cleap.Category` too, a second line).
- **The runtime and the source semantics use a marker** `theorem CleapLibraryModule.<module>.<category> : True := trivial`, which needs no import. Fable's condition was a measurement: with `Lean.Elab.Command` imported into `KicsLean.Core`, `bench` grew from 12 MB to 188 MB, its default run from 0.28 s to 0.34 s, its link from 0.25 s to 0.65 s; the clean build of `KicsLean` and `bench` was unchanged (58 s). Not noise, so markers. CS1 is untouched: no source module imports anything new. The reader counts a marker only in the module it names.
- **I9.2, the list at a leaf (L3).** `Audit/Library.lean` (namespace still `Cleap.Meta.Inventory`) holds `mayImport`, the four library lists, `metaprograms` and the one-element `foundationModules` (`Cleap.Category`, which H3 treats as it treats Lean's toolchain). `Cleap/Meta/Inventory.lean` is deleted. Leaf check `factViolations`: run by `lake exe inventory` on facts read from every module's text (`textFacts`), and by `lake exe audit` on the loaded environment, which also checks that the two readings agree (T2) and that `librarySetOf env` equals the list's library modules among those loaded (L2).
- **I9.3, the audit in two modules (L6).** `Cleap.Meta.Audit` keeps profiles, check 3's axiom walk and memo, `AuditState`, `runAudit`, and check 2's computational walk `compAxioms`/`runComp`. **A generator calls a check at elaboration:** `Cleap.Meta.Lift` calls `compAxioms` on a precondition's `Decidable` instance, and `Cleap.Meta.Capability` calls `runComp`; by L6 they stay. `Cleap.Meta.AuditChecks` holds check 1, the rest of check 2, scope memos and keys (library set from the environment), `auditDecl`, every `#audit_*` command and `#axiom_profile`, the option `cleap.audit.totals`, samples and equality checks. `Cleap.lean` doesn't import it (L8).
- **I9.4.** `scripts/rebuild-sets.py` (section 1). The stage timing of step I7 has not merged, so the script stands alone.

## 3. Tests

| Id | Result |
| --- | --- |
| T1 | 365 → 34 modules (section 1) |
| T2 | `lake exe audit` on the main environment: every loaded module's environment fact equals its text fact and passes the leaf check; library set equals the list's. No violation |
| T3 | `Audit/InventoryTests.lean`: no fact, wrong category, fact in an example, fact in a module in no list (Fable's fourth case), two facts; the text reader on the command, a marker, a foreign marker, a non-library word, indented text |
| T4 | 377 → 131, no generator client (section 1) |
| T5 | `lake build --wfail`, `lake test` (audit), `lake exe inventory`, `lake exe coverage` (366 pin files agree, none changed), `scripts/test-checks.sh` and every check script: green on the tree merged with `be98ca1` |
| T6 | Section 1 |

`library_module` adds no declaration (shown in `Audit/InventoryTests.lean` on a scratch elaboration that is then undone), so it owes no registration fixture; `Audit.Registration.generatorModuleSet` leaves the foundation out.

## 4. Acceptance

1. The list is imported by no module under `Cleap/Meta/`, `Cleap/Std/` or `KicsLean/`: it is `Audit.Library`, imported by `Audit/*` only.
2. No pin changed. Declarations moved between the two audit modules keep their names.
3. Rename rule: `main` moved to `be98ca1` (PR 275) during the step; consumers of moved declarations were searched and the combined tree built. Callers that pass `lib` or `key`: `auditDecl` now takes `lib` explicitly (its one caller passes it); the tests that pass `{}` are unchanged.

## 5. The next module (brief: edits times downstream size)

By the brief's metric, over the landings since 18 December on today's graph: `Cleap.Meta.Keys` 7 × 362, `Cleap.Meta.Lift` 6 × 360, `KicsLean.KeyShape` 5 × 389, `Cleap.Meta.Connect` 5 × 384, `Cleap.Meta.Audit` 5 × 377, `Cleap.Meta.CaseTree` 5 × 362. So `Cleap.Meta.Keys` is next, but the metric is flat (the top six within about 30%). The marginal count is the number to plan on: of the 22 large landings, if one module alone stopped propagating, `Cleap.Meta.Audit` would bring 3 below 250, `Cleap.Std.ProdProj`, `Cleap.Meta.Ext`, `Cleap.Meta.Connect` and `Cleap.Meta.Atomic` one each, `Keys` and `KeyShape` none; the best pair (`Audit` and `ProdProj`) 4. Landings co-edit several near-root modules.

What would move one: split the stable declarations (extensions, syntax, data types) from the bodies that change, and only where the edits were in bodies; classify the hunks first. Much of what `Keys`, `Lift`, `KeyShape` and `CaseTree` rebuild is warranted, since their clients run them at elaboration. Fable recommends a design review before any brief. The planning rule (P5) is the other lever.

## 6. Choices, disagreements, residuals

- **Disagreement with L1:** runtime and source state their fact by a marker, not the command (Fable's ruling, after the measurement). Two forms, one reader.
- **Foundation:** `Cleap.Category` states category generator by its own marker and is listed apart, so H3 treats an edge into it as one into Lean's toolchain.
- **Membership is self-asserted at elaboration** (Fable): a client could write `library_module bridge` and count as library while it is elaborated; the leaf check fails it in CI.
- **The owner scan** reads facts from the environment and checks only the bridge parts imported; the static check of every owner's bridge parts against the list moved to `Audit/Contract.lean`.
- **Client-visible:** a module that runs `#audit_*` or `#axiom_profile` imports `Cleap.Meta.AuditChecks` (two tests updated).
- **`Facts`** has no injectivity or `sizeOf` lemmas: with `NameMap` fields they need `Classical.choice` (R9 found 36).
- **`Cleap.Tests.Negation`** counts a module's statements and now skips the marker.
- **Not done:** taking the tooling modules that tests import (`Audit.Registration`, `Audit.Types`, `Audit.Contract`) off the list where it isn't needed (27 test rebuilds per new module); moving `AuditState`'s check memos (Fable: a separate design change).
