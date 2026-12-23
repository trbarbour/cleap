# Task brief: step I19 (slow proofs, the memo comparison beside the audit, and lost subjects)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I13-I14-I15-V24-P23-A9-G14-M8.md` (section 2), `doc/reports/REPORT-I14.md` section 7, and `doc/DESIGN.md` D29

**Near the root:** no. **After stage A of step I17,** since that version changes what equations cost. I19.1 may come first: it is about coverage and not about time.

## Goal and scope

- **I19.1** A subject that leaves the audit is noticed.
- **I19.2** The sampled comparison of the memos doesn’t wait for the audit.
- **I19.3** `A7Tests` proved faster.

Each is a pull request of its own. You may edit `Cleap/Bridge/AuditEqual.lean`, `AuditAllImports.lean`, `A7Tests.lean` and the checker lemmas that it uses, `scripts/audit-full.lean`, the audit job’s scripts and tests, and new files.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read: `AuditEqual` imports `AuditAll`, so it waits for a verdict that it doesn’t use. `scripts/audit-full.lean` makes the full comparison from `AuditAllImports` and `AuditChecks`. `REPORT-I14` section 4: V19’s to V22’s tests imported the audit through another test, and so the audit left them out; nobody was told. **Not run:** the comparison without the audit; a profile of `A7Tests`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| K1 | A lost subject | The set of subjects is what the inventory says must be audited, less what is excluded by name with a reason, or has another owner that is checked. The audit’s own imports must give that set. If an import line takes a file out, CI fails with the file and the path of imports that did it. |
| K2 | The same sample | The comparison’s roots are the audit’s, name by name and in order. A shift by one name gives another sample with the same count, so the ordered lists are compared, not their lengths. |
| K3 | What stays | The audit as a verdict that is required, the strides 50 and 100, both orders, and the full comparison with its triggers. The isolated job’s stand-in and the trigger tests change with the file. |
| K4 | `A7Tests` | Profile first, by theorem. Then one lemma that states what the checker does, shared, or proofs by cases that let it compute. Splitting the file comes last if at all. |
| K5 | The measure | The time to the last required check, with four modules at a time, beside the seconds of the file. |

## Tests

| Id | Test |
| --- | --- |
| T1 | On a copy, a test file imports the audit through another test: the check fails and names both. An excluded file with a reason passes. |
| T2 | For each of the two walks: the ordered roots and the sampled names, before and after, are equal lists. |
| T3 | An error injected in a memo is found; a subject left out is found. Two tests. |
| T4 | `A7Tests`: the same statements, the same axioms, the same messages; the seconds of each theorem before and after. |

## Acceptance criteria

1. No verdict, sample, stride or trigger changed.
2. K5’s time is reported even if it didn’t fall, with what ran beside it.

## Out of scope

The queue. It stays as it is; an overtake like that of 324 needs a saving for the whole queue. Early builds go on, with the time saved at the last check, the work not used and the delays recorded.

## What to report back

`doc/reports/REPORT-I19.md`, `doc/trace/I19.md`.
