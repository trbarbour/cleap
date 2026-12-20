# Task brief: step I5 (land the two held pull requests: E10, then I4a)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-M1-R2-A2-U2-G7-P16-V17-E10-I4a.md` ("Decisions that affect merging", and its integration policy), `CLAUDE.md`, and `doc/DESIGN.md` D29

## Goal and scope

Pull requests 241 (step E10) and 245 (step I4a) are held. Each is sound in direction and each has one material fault. This step fixes the two faults and merges the two, one at a time, by the procedure of `CLAUDE.md`. It is the first use of that procedure, and its report says how it went.

**Order: 241 first, then 245.** E10 renames a constant that later branches keep meeting, so every merge before it adds stale uses. I4a touches `Audit/Inventory.lean` and `Cleap/Bridge/AuditAll.lean`, which E10 also touches, and already conflicts with `main`; it is refreshed once, after E10.

Parts, in stop order:

- **I5.1** Pull request 241 on current `main`.
- **I5.2** Pull request 245: one normalised value; then on `main` after I5.1.
- **I5.3** The write tool bound to its tree.
- **I5.4** A consumer added on another branch, as a standing test for renames.

Work on the two existing branches. No other brief edits them.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

On Lean 4.25.0, with `main` at `39ebc10` merged with pull request 241 at `c45f29a8` (the merge is clean as text):

- `#check @Cleap.Tests.AtomSurface.gn` after `import Cleap.Tests.AtomSurface`: unknown identifier. `Cleap.Std.gn` resolves.
- `lake build Cleap.Bridge.M1Tests`: four errors, at lines 45, 102, 104 and 244, each "Unknown identifier `Cleap.Tests.AtomSurface.gn`".
- With the four occurrences replaced by `Cleap.Std.gn`: `Cleap.Bridge.M1Tests` builds (259 jobs).

Not checked here: `Cleap.Bridge.AuditAll`, the coverage tool, the pins. This environment can't build them.

By reading pull request 245 at `d03b4cd0`: `auditJobImports` (`Audit/Inventory.lean`) filters and sorts `exampleModules.map (·.1)` with no removal of duplicates; `replaceEntries` writes `normaliseEntries es`. Two identical example entries give one inventory entry and two imports in one write. Codex's open finding on that pull request says the same.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| C1 | 241: the fix | On the branch brought up to date: the four names in `Cleap/Bridge/M1Tests.lean` become `Cleap.Std.gn`. Then search the whole combined tree for every qualified or opened use of a name E10 moved (not only `gn`), including in generated statements and pins. |
| C2 | 241: what is built | `Cleap.Bridge.M1Tests` and `Cleap.Bridge.AuditAll`; the public-constants audit of E10 and the coverage tool; both the M1 number record and E10's optional readable theorem exercised in one module (M1's client, with E10's record in force). |
| C3 | 245: one value | The import block and the example entries are both computed from one normalised list. No function reads the raw list. |
| C4 | 245: conflicts | A module listed twice with different descriptions is refused, naming both. An exact duplicate is removed and reported. |
| C5 | 245: idempotence | One write; rebuild; the check passes; a second write changes nothing. Tested on a tree that contains M1 and E10 together, and on a fixture with a duplicate left by a union merge. |
| C6 | 245: markers | Marker uniqueness is validated before writing. A deleted or conflicting contribution is an explicit error. The union merge driver is applied to as little hand-written text as possible; if the importing logic can live in small generated import modules with ordinary merge semantics, prefer that, and say what was done. |
| C7 | The tool and its tree | `inventory --write` takes its example list from the compiled inventory and its files from the tree. It refuses to write when the two don't match (a hash of the inventory source compiled in, compared with the file on disk), or it is run only through a wrapper that rebuilds first. CI checks and never rewrites. |
| C8 | Procedure | `CLAUDE.md`: record `main`; refresh the selected branch only; CI green for that pair; recheck both commits; merge; then the next. After a refresh that resolved a conflict or changed a file, ask Codex again (`@codex review`) and wait for its state on the new head. |
| C9 | Standing test | For a rename of a public or generated name: before merging, list the consumers on `main` that postdate the branch point and build them on the combined tree. Written into `doc/CHECKS.md` as a step of the procedure for namespace changes, with this case as the example. |

## Theorems

None.

## Tests

| Id | Test |
| --- | --- |
| T1 | 241 refreshed and unfixed: the four errors, recorded once in the report. Fixed: C2's builds and checks. |
| T2 | A fixture inventory with two identical entries: one write gives one entry and one import; the check passes with no second write. |
| T3 | Two entries for one module with different descriptions: refused. |
| T4 | An example added to the inventory source after the tool was compiled: `--write` refuses, or the wrapper rebuilds; the new entry is never rewritten away (C7). |
| T5 | A marker duplicated in a target file: refused before any write. |
| T6 | After both merges: `main`'s CI green; `lake exe inventory` and `lake exe coverage` pass on `main`. |

## Acceptance criteria

1. Both pull requests merged, each with CI green on the recorded pair and Codex with no unresolved finding on the merged head.
2. No other open branch was refreshed for these merges.
3. The report gives, per merge: the recorded `main`, the head, the CI run, and how many CI runs the two merges took in all.

## Out of scope

A GitHub merge queue (Tim's choice; say whether this run argues for one). Moving `num` and `add` (step E11). The global key inventory as local facts (step P17).

## What to report back

`doc/reports/REPORT-I5.md`, and the entry `doc/trace/I5.md`: what else on the combined tree used a moved name; whether the procedure's steps were sufficient or one is missing; the cost in CI runs.
