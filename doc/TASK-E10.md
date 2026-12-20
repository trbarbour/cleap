# Task brief: step E10 (small gaps: a theorem found by its record, a traversal that can't pass by running out, labels, owners)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-R1-A1-G5-G6-V16-P15-E9-U1.md` (its section on U1, G6 items 3 to 5, P15 item 1, and step 1 of its order), `doc/reports/REPORT-U1.md` (in pull request 231), and `doc/DESIGN.md` D29, D42, Q26

## Goal and scope

**Start this step when step U1 (pull request 231) has merged.**

Five small things, none of which changes a theorem a user reads. Each removes a way for a check to say more than it knows.

Parts, in stop order:

- **E10.1** The optional readable theorem is found by its record.
- **E10.2** The reachability walk fails when its fuel ends.
- **E10.3** The inventory of programs without keys: its label.
- **E10.4** The number owner's bridge instances; the amended owner rule.
- **E10.5** Constants in public statements; the test-namespace alias removed.
- **E10.6** The unused `NatOnly` argument.

You may edit `Cleap/Bridge/GraphGen.lean` and `GraphGenPair.lean` (the read step only), `Cleap/Bridge/G6Tests.lean`, `Cleap/Bridge/P15Inventory.lean`, `Audit/`, `Cleap/Std/` (the number owner's modules), `Cleap/Bridge/Binder.lean` (E10.6) and the sources that open the alias. `doc/TASK-U2.md` extends the readable graph's evaluator in `Cleap/Bridge/GraphRead.lean`; `doc/TASK-R2.md` edits the negative modules. Merge `main` before review.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** Follow the integration rules of `doc/CHECKS.md` (20 December): `AuditAll` no longer pins totals, and a PR merges `main` only for a textual conflict or a need, not before review. Every command that emits a declaration has a registration test and an injected-failure test with a retry (step E9). Do not edit `doc/DESIGN.md`.

## What was checked before this brief

By reading, not by running. On pull request 231's head `45a10cf`, `emitReadIf` (`Cleap/Bridge/GraphGen.lean`) begins `unless (← getEnv).contains (q ++ `graph_iff) do return none`: the test is the name. On `main` at `6465d2f`, `reachedConsts` (`Cleap/Bridge/G6Tests.lean`) loops `while n > 0` and returns `seen` after the loop, whether the work list is empty or not. `Cleap/Bridge/P15Inventory.lean` pins 212 entries (87, 76, 49) under the label "main 359c486 + P15.3"; REPORT-P15's after-table has 206 (87, 75, 44).

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| A1 | The record | The graph command records the optional theorem it generated, with the route (an extension entry: query, theorem name, statement). The soundness and coverage commands read the record. A name in the environment with no record is ignored, and the base request proceeds. |
| A2 | A user's alternative | Accepted only by explicit registration (an attribute naming the query), and checked to have the expected shape at registration, with the generator's error if it hasn't. |
| A3 | The walk | `reachedConsts` returns an error, or a result marked incomplete, when fuel ends with work left. A test that a constant is absent fails on an incomplete result. |
| A4 | The walk's reach | Its namespace filter and named-instance check are pins for `HoleScalar`; the doc comment says they aren't a general audit of bridge classes. |
| A5 | The inventory's label | The pin records the revision and the import set it was computed at, as data in the pinned output, apart from the name of the experiment. The report's table and the pin are reconciled, or the difference is explained entry by entry. |
| A6 | Owner rule | An owner may hold instances of a class defined in the bridge, in its explicitly listed bridge part. The two owner checks stay conjunctive; a competing instance is refused; the audit labels the case. The audit's "runtime class" is renamed so that runtime and bridge classes are told apart. No exception for bridge modules in general. |
| A7 | The number owner | The remaining bridge instances on `N.L` move to the number owner's bridge module. Dependency direction is kept: the owner's bridge part imports the bridge class, never the reverse. |
| A8 | Public constants | `gn`, and every other constant that a generated public statement reaches (through aliases too), lives in a library module. The audit computes the constants reachable from generated statements and fails on one in a test namespace. |
| A9 | The alias | The remaining `open Cleap.Tests (N)` users move to `open Cleap.Std (N)`; the export is removed. `doc/CHECKS.md` notes that qualified old names and namespace opens were already affected by U1. |
| A10 | `NatOnly` | The unused argument of the number selection's realisation theorem goes; generator and client fixtures change together; the old statement stays as a corollary where a client uses it. |

## Theorems

None, apart from A10's corollary.

## Tests

| Id | Test |
| --- | --- |
| T1 | After `#logic_graph relW …` (outside the readable fragment), `theorem relW.graph_iff : True := trivial`; then the soundness request: it succeeds, with no read claim. Before the change, record what happened (this mutant wasn't run in review). |
| T2 | A user theorem of the right shape under the name, unregistered: not picked up. Registered: used. Registered with a wrong shape: refused at registration. |
| T3 | Rollback: a failure injected after the record is written; nothing remains; retry. |
| T4 | `reachedConsts` with fuel 3 on a definition with a longer chain: incomplete, and the absence test fails. A wrapper outside the traversed namespace that reaches `HoleScalar`: found, or reported as outside the walk's reach by name. |
| T5 | A fixture instance of a bridge class in an owner module not listed as its bridge part: refused (A6). |
| T6 | A fixture generated statement that mentions a test-namespace constant: the audit fails (A8). |
| T7 | A minimal client that imports supported modules only and runs the first page's commands. |

## Acceptance criteria

1. No generated theorem a user reads changes its statement, apart from `gn`'s home.
2. The exception list stays empty; pins move only by counts and by A5's label.
3. A docs-only change still skips CI.

## Out of scope

Renaming namespaces to match modules. Extending the readable fragment (U2).

## What to report back

`doc/reports/REPORT-E10.md`: what T1 did before the change; anything A8's audit found besides `gn`; the reconciled inventory. The trace entry is `doc/trace/E10.md` (it replaces the reservation of TRACE section 130; `doc/CHECKS.md`, integration rules).
