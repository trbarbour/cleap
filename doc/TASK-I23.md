# Task brief: step I23 (paths for messages only, and landings measured by work)

24 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/reports/REPORT-I21.md` (sections 5 to 7), [the review of the Lean work](REVIEW-LEAN-THROUGH-413.md) (I21) and `doc/DESIGN.md` L13, L26, D29

**Near the root:** `Cleap/Meta/AuditChecks.lean`, which audit commands use and generators don't.

## Goal and scope

The audit finds for each of 30,142 names a path to each of its axioms, and reads it only where the axiom isn't allowed. That takes 20 of its 82 seconds, at the end of every build that audits. And a landing on a slow machine looks like a slow change.

Parts, in stop order, each worth landing alone:

- **I23.1** Check 3 computes a path only for a violation.
- **I23.2** `scripts/merge-log.py` reports for each landing its seconds of work and the speed of its machine, beside the clock.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

- **Read:** `auditDecl` calls `axiomReport`, which gives every axiom its path, and reads the paths only in the loop over what is outside the profile. Check 2 has the wanted shape already.
- **Run:** `axiomReport` finds an axiom behind a theorem and behind an opaque constant, with its path. For a name that isn't declared it answers "no axioms". `auditDecl` refuses such a **root** in its first line, but nothing refuses a constant that is met on the way.
- **From the step's own thread,** after the landing of PR 405: in five builds of more than 480 modules a second of work took 0.304 to 0.311 seconds of clock, against 0.30 to 0.32 in the trial. The comparison of the memos ended 24 to 38 seconds before the audit in all nine.
- Not run: the change. Twenty seconds is what the part takes now, and an estimate of the saving.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Y1 | The verdict | From the set of axioms alone (`axiomsOf`), which is computed always and for every name. A path decides nothing |
| Y2 | The path | `pathTo`, unchanged, for an axiom that is reported. So the messages stay as they are, letter for letter |
| Y3 | A constant that isn't declared, met on the way | A fault of its own that names it, found by the walk and not by the search for a path. In an environment made by imports it doesn't happen, so it costs nothing and is tested on one made by hand |
| Y4 | A body that isn't loaded | As now. The step shows with a test that the verdict doesn't depend on whether somebody asked for a path |
| Y5 | The speed of a machine | Seconds that the modules common to two builds took, by their ratio. Reported with the number of common modules, and with no factor for fewer than 100. The clock's figure stays beside it, and so does the wait for other jobs |
| Y6 | Which figure decides | The clock at the last required check, for whether people wait less. The seconds of work, for whether a change is to blame. A rule says beforehand which of the two it means |

## Tests

| Id | Test |
| --- | --- |
| T1 | A name with two paths to a forbidden axiom; one behind a sealed body; one behind a private body; two forbidden axioms: the old and the new messages are equal |
| T2 | A missing body and an undeclared constant fail where no path is asked for |
| T3 | All verdicts and profiles of the tree, before and after: equal. CM1 and the comparison of the memos run |
| T4 | The whole audit, four times, alternating, on one machine |
| T5 | The factor for the five pairs of REPORT-I21 section 5, from GitHub's logs. The edit of a test, with five common modules, gets none |

## Acceptance criteria

1. No verdict, profile or message changes.
2. The report gives the saving as measured at the end of the build, also if it is less than twenty seconds.

## Out of scope

Check 1, which takes 25 seconds; dividing the audit; a gate made of the second kernel.

## What to report back

`doc/reports/REPORT-I23.md`, `doc/trace/I23.md`.
