# Task brief: step M3 (the acceptance test: a result that isn't the private variable)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-M2-R3-A3-U3-G8-P17-E11-I5-V18-CB2.md` ("Suggested next acceptance test"), and `doc/DESIGN.md` D41, D43, Q26

## Goal and scope

**Start this step when step R4 has merged.**

> `shifted`: public `lo hi : N`, `let y : N := free`, `atom!(lo ≤ y) &> atom!(y ≤ hi) &> y + 1`.
> `shifted'`: the same with the private binder written between the two public ones.

It is M2 with one change, and the change is the point: the result is computed from the private variable. Checking a value now needs the image of the result as well as the guards.

Parts, in stop order:

- **M3.0** What each command does on the two queries today, pinned.
- **M3.1** The positive side and the readable graph.
- **M3.2** A generated witness.
- **M3.3** Two exclusions with two reasons.
- **M3.4** Absence once, specialised to a value.
- **M3.5** The other placement; no budget.
- **M3.6** The client.

You may edit the generators where the queries need something small that earlier steps left out, test modules and a new client. A gap that needs a new rule, reader or law is reported and stopped at.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

In Lean, for `G lo hi v := ∃ y, lo ≤ y ∧ y ≤ hi ∧ v = y + 1`: `G lo hi v ↔ 1 ≤ v ∧ lo ≤ v - 1 ∧ v - 1 ≤ hi`; `lo ≤ hi → G lo hi (lo + 1)`; `(∃ v, G lo hi v) ↔ lo ≤ hi`; `¬ G lo hi 0`; `hi + 1 < v → ¬ G lo hi v`. And `0 ≤ 0 - 1 ∧ 0 - 1 ≤ 3` holds: with `lo = 0`, zero passes the shifted bounds under truncated subtraction, so only `1 ≤ v` excludes it.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| N1 | The client | One module importing supported library modules only: the two queries, a declared table, commands, and statements shown by `#check` or one-line examples. No witness, specification, reply or certificate by hand. |
| N2 | Readable graph | `1 ≤ v ∧ lo ≤ v - 1 ∧ v - 1 ≤ hi`, generated through step U3's shift law, with the lower bound present. Both claims read through it. |
| N3 | Witness | `any (lo, hi)` with `lo ≤ hi`: "has a result", witness `lo + 1`, labelled as generated from the source law (R4's S8, S9). |
| N4 | Zero | `value (lo, hi) 0`: excluded as outside the image, by R4's rule. At `lo = 0` the bounds alone wouldn't exclude it; a test shows the reason printed is the image. |
| N5 | Above | `value (lo, hi) v` with `v > hi + 1`: excluded by inversion, a guard failing at the one preimage. A different printed reason from N4. |
| N6 | Reversed | `hi < lo`: absence certified once, by the joint contradiction; `value` at any `v` answered through R3's conversion. |
| N7 | Four things apart | Positive membership; eventual coverage under schedule assumptions; the two kinds of negative answer; and the provenance each reply reports. The tests check each separately, and no test infers one from another. |
| N8 | Placement, budget | `shifted'` has the same interface, graph and replies. With a zero budget, N3, N4, N5 and N6 are unchanged, with the cut shown beside each. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| F1 | N2's generated statements | Required for M3.1 |
| F2 | N3: existence iff `lo ≤ hi`, with the generated witness | Required for M3.2 |
| F3 | N4 and N5 at `(0, 3)` and `(1, 3)`: 0 excluded by the image; 5 excluded by inversion; 1 (at `lo = 0`), 2, 3, 4 covered where they should be | Required for M3.3 |
| F4 | N6 at `(3, 1)` | Required for M3.4 |
| F5 | N8: graphs of the two placements agree; the zero-budget replies | Required for M3.5 |

## Tests

| Id | Test |
| --- | --- |
| T1 | M3.0's pins. |
| T2 | A scratch readable graph without `1 ≤ v`: admits 0 at `(0, 3)`; the generated one doesn't. |
| T3 | The mutant that returns `y` (M2's query): `shifted`'s claims refuse it at `(1, 3)`, output 1. The mutant that returns `y + 2`: refused at output 2. |
| T4 | Equal endpoints `(2, 2)`: the singleton 3. |
| T5 | The replies at `(0, 3)`, `(1, 3)`, `(2, 2)`, `(3, 1)`, for `any` and for the values 0 and 5, verbatim in the report, with the reason each gives. |
| T6 | M1's and M2's clients and tests, unchanged. |

## Acceptance criteria

1. The client builds alone and is at most a page.
2. Axioms: at most `propext`, `Quot.sound`; no classical axiom.
3. The report's three-column table, and every place the step stopped.

## Out of scope

A result other than successor of the private variable. Two private unknowns. A pair among the inputs.

## What to report back

`doc/reports/REPORT-M3.md`, and the entry `doc/trace/M3.md`. Design findings matter most: whether the two reasons of N4 and N5 came from one rule or two; what a reader of the client still can't tell; the next result shape worth a test.
