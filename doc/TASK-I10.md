# Task brief: step I10 (integration: refuse by default, one file for each contribution, the long comparison shortened)

21 December 2026 (second round) · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-V20-M4-G10-A5-P19-E13-I7-I8-I9.md` (section 6), `doc/integration/PLAN.md` (section 7), and `doc/DESIGN.md` D29

**Near the root:** nothing. Scripts, workflows, `Audit/` data files and documentation. **It lands first and alone**, since it changes the rules by which the others land.

## Goal and scope

The queue now meets its median target. What is left is two gaps in the scripts that decide which gate applies, two shared files that nearly every change edits, and one gate of about 50 minutes.

Parts, in stop order:

- **I10.1** The two classification gaps.
- **I10.2** The time after the last applicable gate, in the log.
- **I10.3** One file for each contribution: the self-tests of the checks and the inventory's examples.
- **I10.4** The memo comparison shortened.
- **I10.5** Two measurements: stores missed after a documentation-only landing, and the audit's memo state.
- **I10.6** The two-change trial parked (Tim, 21 December).

You may edit `scripts/`, `.github/`, `Audit/Inventory*.lean`, `doc/CHECKS.md`, `doc/integration/`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run on `main` at `2be31e9`:

- `excluded_kind` of `scripts/integrate.py` over every tracked file of `Audit/`: it returns no class for `Audit/Library.lean` (which defines `mayImport`), **and none for `Audit/Inventory.lean`** (which defines the inventory's checks and the excepted edges). The review found the first.
- `MEMO_PATHS` in the same script names `Cleap/Meta/Audit.lean` and not `Cleap/Meta/AuditChecks.lean`, where step I9 moved the structural and scope memos. The workflow's trigger names both. So a refresh that brings in a change to `AuditChecks.lean` is treated as if the comparison were advisory. CM1's text in `doc/CHECKS.md` has the same omission.
- `scripts/merge-log.py` over the twelve landings from 279 to 289: approval to landing has a median of 9.5 minutes, the slowest 71; ten of twelve within 45. The table is in `doc/integration/merge-log.md`, section 3.7.
- The comparison's nine recorded runs on pull requests took 40 to 113 minutes, with a median of 53. It was the last gate of 284 (41 minutes after `all green`).
- Of the twelve landed changes, seven edited both `Audit/InventoryExamples.lean` and `Cleap/Bridge/AuditAllImports.lean`, and four `scripts/test-checks.sh`. Four of the twelve had a refresh with a conflict, each of which asks for a new review.
- `candidate-history` for 21 December: 0 of 17 neighbouring pairs admitted (0 of 46 the day before).
- `scripts/__pycache__/rebuild-sets.cpython-313.pyc` is tracked in git (it came with step I9) and `.gitignore` has no line for it.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| K1 | What is audit policy | Every tracked `.lean` file under `Audit/` and every `Cleap/Meta/Audit*.lean`, unless it is on a short list of generated or pure data (`InventoryExamples.lean`, the pins). A new file is policy until it is listed. The self-test enumerates the tracked files and prints the class of each, so that a new one is seen. |
| K2 | The memo gate's paths | Read from the workflow file's own trigger, by the script, so that there is one list. CM1's text says so. |
| K3 | The log | Adds the time from the last applicable gate to the merge, where the gates are `all green`, the memo comparison when it applied, and the review; and names the last gate. A superseded head's runs are counted apart. |
| K4 | Self-tests of the checks | One file for each section or step under `scripts/checks.d/`, run in sorted order by `scripts/test-checks.sh a` and `b`; each file states its half. A missing or unlisted half fails. No test is lost: the names of the cases before and after are compared in the report. |
| K5 | The inventory's examples | Each example's entry becomes a file of its own that the inventory executable reads, as the pins are; the entry is added with the module and conflicts with nothing. If an elaborated module needs the list, say which, and keep that list generated. |
| K6 | `AuditAllImports.lean` | Stays one generated file, since Lean needs an import list. A refresh whose only conflict is in generated files is repaired as `doc/CHECKS.md` rule 5 says and **keeps the earlier review** (Tim, 21 December) when the script itself has checked both conditions: the merge differs from a conflict-free one only in the files that `lake exe inventory --write` writes, and running it again changes nothing. It computes the list of those files from the command, not from a copy. Otherwise a new review is asked for. |
| K7 | The comparison's time | First its profile by part (the build, each order, each walk). Then split it into parallel jobs by order or by a partition of the roots, with a job that checks that the parts cover every root once. The verdict is unchanged: every root, both orders. Target: under 20 minutes. |
| K8 | Documentation-only landings | Such a landing changes the tree and publishes no store. Measure over this round how often the next refresh missed and what it cost. Change the key (a hash of the files the build reads) only if it cost more than five minutes for a typical landing. |
| K9 | The audit's memo state | Measured, not changed. Replay the landings that I9's analysis names, with the check memos of `AuditState` apart from the state generators use, and time real builds. Recommend or drop it. |
| K10 | The trial of two changes | **Parked** (Tim, 21 December). `candidate --land` refuses, naming the decision; the dry run and its tests stay; `CLAUDE.md` needs no amendment. At each selection the log records whether another ready change would have been admitted, and why not, so that the question can be reopened on evidence. |
| K11 | Tracked bytecode | Removed, with a line in `.gitignore`. |

## Theorems

None.

## Tests

| Id | Test |
| --- | --- |
| T1 | K1: `Audit/Library.lean`, `Audit/Inventory.lean` and an invented `Audit/New.lean` are policy; `InventoryExamples.lean` and a pin are not. |
| T2 | K2: a refresh that brings in `Cleap/Meta/AuditChecks.lean` makes the comparison required again. |
| T3 | K4: the cases before and after, equal; a file with no half fails. |
| T4 | K5: two scratch branches, each adding an example, merge on GitHub's terms (no attributes) with no conflict in the examples. |
| T5 | K7: a root left out of the partition, and one in two parts, both fail; an injected wrong memo is found by the split comparison. |
| T6 | The log over this round's landings against the API. |
| T7 | K6: a refresh with only regenerated files keeps the review; the same with one hand-edited line in a generated file, and with one other file changed, asks for a new one. |
| T8 | K10: `candidate --land` refuses and changes nothing. |

## Acceptance criteria

1. Every check that ran before still runs, with the same verdict.
2. The step's own landing follows the present rules.

## Out of scope

A remote store. The merge queue. Any change to what a check decides.

## What to report back

`doc/reports/REPORT-I10.md`, and the entry `doc/trace/I10.md`: K3's table for the round; the comparison's time before and after; K8 and K9's figures with a recommendation each.
