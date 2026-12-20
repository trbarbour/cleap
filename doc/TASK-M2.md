# Task brief: step M2 (the milestone: two public endpoints and a private witness)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-M1-R2-A2-U2-G7-P16-V17-E10-I4a.md` (its item F6, and step 2 of its recommended order), and `doc/DESIGN.md` D41, D43, Q26

## Goal and scope

**Start this step when step R3 has merged.**

> `between`: public `lo hi : N`, `let y : N := free`, `atom!(lo ≤ y) &> atom!(y ≤ hi) &> y`.
> `between'`: the same with the private binder written between the two public ones.

Its readable graph on total numbers is `lo ≤ v ∧ v ≤ hi`. A result exists iff `lo ≤ hi`, with `lo` as a witness; absence holds when `hi < lo`. M1 had one public number at the first leading position, and its negative record derived its realisation from that. Two endpoints force the negative record to consume the actual selection and the opened body.

Parts, in stop order:

- **M2.0** What each command does on the two queries today, pinned.
- **M2.1** The positive side for two public numbers and one private.
- **M2.2** The negative record from the selection.
- **M2.3** Existence, absence, and one excluded value.
- **M2.4** The private binder between the public ones.
- **M2.5** No budget.
- **M2.6** The client.

You may edit the generators where the queries need something small that earlier steps left out, test modules and a new client. A gap that needs a new rule, reader or law is reported and stopped at.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

In Lean: `(∃ v, lo ≤ v ∧ v ≤ hi) ↔ lo ≤ hi`, with `lo` as the witness.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| N1 | The client | One module importing supported library modules only: the two queries, a declared table, commands, and the statements shown by `#check` or one-line examples. No specification, reply, certificate, reader or graph term by hand. |
| N2 | Positive | Soundness and coverage at each `(lo, hi)`; `graph_iff` with `lo ≤ v ∧ v ≤ hi`; both claims read through it. |
| N3 | Existence | The request `any (lo, hi)` of step R3. For `lo ≤ hi`: "has a result", witness `lo`, by `graph_iff`, with no search. |
| N4 | Absence | For `hi < lo`: certified by the joint contradiction under the private binding, as a printed tree. |
| N5 | One value | For `lo ≤ hi` and `v` outside the interval: `value (lo, hi) v` excluded by step R3's value rule. Never "no result". |
| N6 | Placement | `between` and `between'` have the same public interface, the same graph (a theorem), the same replies. The selection names the binders; position among the private binders decides nothing. |
| N7 | Swapped endpoints | The query with `hi`, `lo` exchanged in the selection is another graph; a theorem that they differ at `(1, 2)`. Swapping must never be silent. |
| N8 | No budget | N4's certified absence and N3's witnessed existence are unchanged with a zero budget, and the cut is shown beside each. |
| N9 | One record | Positive claims, the readable graph and the replies are about one graph record, built from the selection. Pointing the negative side at `bounded`'s record fails. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| F1 | N2's generated statements for `between` | Required for M2.1 |
| F2 | N3 and N4: existence iff `lo ≤ hi`; the certified absence | Required for M2.3 |
| F3 | N5 at `(1, 3)`: 0 and 4 excluded, 1, 2, 3 covered | Required for M2.3 |
| F4 | N6: `between.graph` and `between'.graph` agree | Required for M2.4 |
| F5 | N8 | Required for M2.5 |

## Tests

| Id | Test |
| --- | --- |
| T1 | M2.0's pins. |
| T2 | Equal endpoints `(2, 2)`: a singleton; 2 covered; 1 and 3 excluded. |
| T3 | `(3, 1)`: absence certified; `value (3, 1) 2` answered through the conversion. |
| T4 | N7's swapped selection. |
| T5 | The mutant that returns `lo` and not `y`: its readable graph is `v = lo ∧ lo ≤ hi`; `between`'s claims refuse it at `(1, 3)`, output 2. |
| T6 | N9's wrong record. |
| T7 | M1's client and tests, unchanged: it stays the permanent acceptance test. |
| T8 | The replies at `(1, 3)`, `(2, 2)`, `(3, 1)`, verbatim in the report. |

## Acceptance criteria

1. The client builds alone and is at most a page.
2. Axioms: at most `propext`, `Quot.sound`; no classical axiom.
3. The report's three-column table, and every place the step stopped.
4. An importing client's view by name for everything the commands emit.

## Out of scope

Two private unknowns. A pair among the inputs. A negative search.

## What to report back

`doc/reports/REPORT-M2.md`, and the entry `doc/trace/M2.md`. Design findings matter most: what the negative record needed from the selection that M1's didn't; whether placement was free or cost a lemma; the next query that crosses a boundary this one doesn't.
