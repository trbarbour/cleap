# Task brief: step E14 (two attribution matters: a claim derived twice on purpose, and the older numeral spelling)

21 December 2026 (second round) · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-V20-M4-G10-A5-P19-E13-I7-I8-I9.md` (section 5, E13), and `doc/DESIGN.md` D42

**Near the root:** none. Leaf modules, `Cleap/Std/Ground.lean` (two declarations deleted) and the coverage tool.

## Goal and scope

A small step, to be taken when a thread is free.

Parts, in stop order:

- **E14.1** The exception for a test that derives twice.
- **E14.2** `gn` deleted.
- **E14.3** The diagnostic for competing providers.

You may edit `Cleap/Bridge/B7*.lean`, `Cleap/Std/Ground.lean`, `Cleap/Meta/Provider.lean` and its tests, `Audit/`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Searched on `main` at `2be31e9`: in Lean code `gn` occurs in its definition, in `gn_eq_num`, and in one example of `Cleap/Bridge/E12Numeral.lean`; elsewhere in comments only. `B7Names` and `B7NamesOne` each derive the claims of `B7Base.b7q` under different sets of schedules in scope: that is their purpose.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| S1 | B7 | The two modules keep deriving independently. The exception is listed with its reason and names the two modules and the claims; a third module that derives them, or a production module on the list, fails. A client that wants the claims gets them from one provider. |
| S2 | `gn` | Deleted with its theorem, at the compatibility boundary this pull request states: the note in `Ground.lean` names the replacement `KicsLean.num`. An old client's text is compiled in a scratch file first and the error it gets is recorded. |
| S3 | The check | Stays a command and a step of CI. It lists both providers. It runs also at the first command that consumes a protected name. No refusal while importing. |

## Theorems

None.

## Tests

| Id | Test |
| --- | --- |
| T1 | S1: the third module; the production module. |
| T2 | S2: no occurrence in Lean code; the old client's error. |
| T3 | S3 in both import orders, at the consuming command. |

## Acceptance criteria

1. The rename rule of `doc/CHECKS.md` for `gn` and `gn_eq_num`.

## Out of scope

Providers for other owners.

## What to report back

`doc/reports/REPORT-E14.md`, and the entry `doc/trace/E14.md`: whether any other test derives a claim twice.
