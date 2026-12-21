# Task brief: step P19 (typed reasons for the other connections; a binder's identity)

21 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-E12-G9-P18-A4-R4-M3-I6-V19.md` (section 4, P18), and `doc/DESIGN.md` Q24

**Near the root:** yes: `Cleap/Meta/Keys.lean`, `Cleap/Meta/Connect.lean`, `Cleap/Meta/Lift.lean` (about 350 modules downstream each). **Start this step when step I9 has merged**, and make it one pull request, so that the tree is rebuilt for it once.

## Goal and scope

P18 gave key connection typed reasons and kept every attempt. The connections for monotonicity, legality, goodness and typing still fail with text. And a reason that names a binder names it by a printed name.

Parts, in stop order:

- **P19.1** The shared machinery, extracted from keys without changing its behaviour.
- **P19.2** Monotonicity and legality.
- **P19.3** Goodness and typing.
- **P19.4** A binder's stable identity.
- **P19.5** The knot table corrected.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| R1 | Shared | Attempt tracking, transport of a reason through exceptions, and presentation. One implementation, used by all connections. |
| R2 | Per connection | The reasons themselves: an inductive type per connection, with no catch-all constructor carrying text. |
| R3 | Faults | An unexpected failure stays a fault when a later attempt succeeds; it is reported beside the success. A malformed tag is a fault, never an ordinary unsupported case. |
| R4 | Classification | Tested as data. Changing a message's wording changes no test of classification. |
| R5 | Identity | A binder keeps one identity from the source through lifting: an index assigned at the source, carried by the lifted forms. An optional source name and span ride along for presentation only. Neither a pretty name nor an introduced name is evidence of identity, or a key of classification. |
| R6 | The knot | The table of P18 says, per recursive group proved in the future form: the internal hypothesis; the public obligation left after the wrapper discharges it; whether any caller uses an extension. All 61 groups have the obligation. "Unused" is a fact about callers and is printed as that. |
| R7 | Vacuity | Reported at a call site. No property of a callee is derived from one caller. |

## Theorems

None new; every existing connection theorem is still generated, with unchanged statements.

## Tests

| Id | Test |
| --- | --- |
| T1 | P18's key tests unchanged after R1's extraction, as data. |
| T2 | For each of the four connections: one client per reason constructor, and one fault (R3). |
| T3 | Two binders with the same printed name in one body: reasons tell them apart (R5). A binder renamed in the source: same classification, new presentation. |
| T4 | A message reworded in a scratch branch: no classification test changes (R4). |
| T5 | R6's table, generated, compared with the checked-in copy. |
| T6 | Registration and injected failure with retry for every command touched. |

## Acceptance criteria

1. No statement of a generated theorem changes; pins move only for declarations whose bodies changed, each explained.
2. The rename rule of `doc/CHECKS.md`.
3. One pull request.

## Out of scope

New connections. Spans in editor diagnostics. Changing what any connection proves.

## What to report back

`doc/reports/REPORT-P19.md`, and the entry `doc/trace/P19.md`: reasons per connection with counts over the tree (in the report, from a run); faults found; the rebuild set this step caused, from step I9's script.
