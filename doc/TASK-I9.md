# Task brief: step I9 (what a change rebuilds: library membership local; the audit's checks off the generators' path)

21 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-E12-G9-P18-A4-R4-M3-I6-V19.md` (section 1, "the longer-term design lever is import fan-out"), `doc/integration/PLAN.md` (section 3 item 5, P4), and `doc/DESIGN.md` D29, D32

**Near the root:** yes, and it is the round's one such change: `Cleap/Meta/Inventory.lean`, `Cleap/Meta/Audit.lean`, and one line in every library module. **It is selected for landing before the round's other code changes where the queue allows**, so that they are refreshed over it once.

## Goal and scope

`Cleap.Meta.Inventory` holds the list of the library's modules. `Cleap.Meta.Audit` imports it, the generators import that, and 372 of 560 modules are downstream. Since 18 December the list was edited in 29 commits, and 62 of the 64 changed lines were entries: adding a library module rebuilds two thirds of the tree. Separately, the audit's structural checks and their memos live in the module whose axiom walk the generators call, so a change to a check rebuilds every client.

Parts, in stop order:

- **I9.1** Library membership as a fact a module states about itself.
- **I9.2** The list at a leaf, as a check.
- **I9.3** The audit in two modules.
- **I9.4** The rebuild sets, before and after.

You may edit `Cleap/Meta/Inventory.lean`, `Cleap/Meta/Audit.lean` and what imports them, `Audit/`, every library module (one line), and the checks' self-tests. `doc/TASK-P19.md` starts when this has merged.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

On `main` at `690964a`: `inGeneratedScope` and four other definitions in `Cleap/Meta/Audit.lean` take `lib := Cleap.Meta.Inventory.librarySet`; `Cleap/Meta/Capability.lean` uses `runAudit`, `runAxioms`, `axiomsOf`, `unionNames` and `Profile.ofAxioms` from the audit module, to print axiom profiles, and no generator calls `auditNames`, `auditDecl` or the structural checks. The counts are in `doc/integration/PLAN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| L1 | The fact | A one-line command at the head of each library module records the module's category in an environment extension. Whether a constant's module is a library module is read from the environment: the module of any constant present is imported, so its fact is present. |
| L2 | Same verdicts | For every module the new predicate agrees with the present list. Proved or checked exhaustively over the tree in a test, and the audit's pins don't move. No import can change a verdict (V2 of step E4): a module with no fact is treated as every non-library module is now. |
| L3 | The list | Stays in `Audit/`, imported by nothing in the library, as the check that every stated fact matches the category the list gives, and that no module is in two categories or in none. Adding a library module edits the new module and the leaf list, and nothing between. |
| L4 | Scope keys | `scopeKey` and the memos that hash the library set take the set from the environment's facts. A memo isn't shared across environments with different sets, as now. |
| L5 | Not a data file | The list isn't read from a file at elaboration. Lake wouldn't see that input, and a cache hit would stop preserving the verdict. |
| L6 | The audit's two parts | One module with what generators call (profiles, the axiom walk and its memo, the extensions generators write). One with the structural checks, check 2, their memos, sampling and the equality checks, imported by audit commands only. If a generator turns out to call a check at elaboration, the step reports it and leaves that check where it is. |
| L7 | Measure | A script computes, from the import graph and the list of files a change touches, its rebuild set. It prints the figure for each landing since 18 December before and after this step's graph, and is added to the stage timing of step I7 if that has merged. |
| L8 | No umbrella | No module is introduced that re-exports both parts for convenience. |

## Theorems

None, apart from L2 if it is proved.

## Tests

| Id | Test |
| --- | --- |
| T1 | A new library module added in a scratch branch: the modules Lake rebuilds are the new module, the leaf list and the audit's aggregate; before this step, record the count. |
| T2 | L2 over every module of the tree. |
| T3 | A library module with no fact; a fact with the wrong category; a fact in a module the list calls an example: three failures of the leaf check, each naming the module. |
| T4 | A change to a structural check's memo in a scratch branch: no generator client rebuilds. |
| T5 | The whole audit, inventory and coverage, with unchanged pins. |
| T6 | L7's table. |

## Acceptance criteria

1. `Cleap.Meta.Inventory`'s list is imported by no module under `Cleap/Meta/`, `Cleap/Std/` or `KicsLean/`.
2. No pin changes except where a declaration moved between the two audit modules, each explained.
3. The rename rule of `doc/CHECKS.md`: consumers on `main` newer than the branch point that name a moved declaration, searched and built on the combined tree.

## Out of scope

Narrowing what `@[logic]` clients import from the generators. Renaming namespaces to match modules. Splitting `Cleap.Bridge.AbsCases` or `AuditAll`.

## What to report back

`doc/reports/REPORT-I9.md`, and the entry `doc/trace/I9.md`: L7's figures; whether a generator called a check; the next module by edits times downstream size, and what would move it.
