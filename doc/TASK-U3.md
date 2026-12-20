# Task brief: step U3 (the readable graph: two elimination laws, and products)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-M1-R2-A2-U2-G7-P16-V17-E10-I4a.md` (its section on U2), `doc/reports/REPORT-U2.md`, and `doc/DESIGN.md` Q26

## Goal and scope

Step U2 eliminates a private unknown that is returned as itself. Two neighbouring shapes come up at once, and each has a side condition that is easy to drop.

Parts, in stop order:

- **U3.1** A returned `y + k`.
- **U3.2** A private unknown fixed by an equation `y = e`.
- **U3.3** Total extension for products.

You may edit `Cleap/Bridge/GraphRead.lean`, the read step of the graph generators, and U1's and U2's tests. `doc/TASK-G8.md` uses the reader for joint claims and adds no law.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

In Lean: `(∃ y, P y ∧ v = y + k) ↔ k ≤ v ∧ P (v - k)` for every `P`, `k`, `v`; and with `P := (· = 0)`, `k = 1`, `v = 0`: `P (v - k)` holds and no `y` has `P y ∧ 0 = y + 1`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| L1 | Shift | For result `y + k`: the readable graph is `k ≤ v ∧ P (v - k)`. The lower bound is part of the law. |
| L2 | Substitution | For a guard `y = e` with `e` independent of `y` and denoting a natural number in the same environment: substitute. The other guards are kept, and so is every definedness premise `e` carried. |
| L3 | Not covered | An arbitrary linear equality in `y` (a coefficient other than one, or `y` on both sides) needs divisibility and sign reasoning. It is refused by name; the existential form is emitted, labelled. |
| L4 | The numeral theorem | A predicate over numbers can't say that a represented value is a numeral. The soundness corollary keeps the theorem that it is. |
| L5 | Products | Total extension is componentwise; the converse uses a permitted free value. A private pair contributes two existential numbers, shared by every projection of that pair: a field that occurs twice never gets two witnesses. |
| L6 | Laws, not a normaliser | Each case is a proved law instantiated by the generator. No general simplifier of source terms. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| D1 | L1, and a generated `graph_iff` for `let y := free; atom!(x ≤ y) &> y + 1` | Required for U3.1 |
| D2 | L2, and a generated `graph_iff` for a query with `y = x + 1` and another guard on `y` | Required for U3.2 |
| D3 | L5: total extension and its converse for a pair of numbers | Required for U3.3 |
| D4 | A generated `graph_iff` for a private pair read through `p.1` twice and `p.2` once | Required for U3.3 |

## Tests

| Id | Test |
| --- | --- |
| T1 | `v = k - 1` for a positive `k`: not a result; a scratch law without the lower bound admits it. |
| T2 | `y = e` where `e` mentions `y`: refused. Where `e` can fail to denote a number: the definedness premise appears in the readable graph. |
| T3 | `2 * y = x`: L3's refusal, and the existential form. |
| T4 | D4's query: a scratch reader that gives `p.1` two independent witnesses produces a graph that differs at a concrete value. |
| T5 | U1's, U2's and M1's tests, unchanged. |

## Acceptance criteria

1. Axioms of generated declarations: at most `propext`, `Quot.sound`.
2. No walk in the reader passes by exhausting its fuel.
3. Both claims are restated through each new equivalence, and the underlying claims stay exposed.

## Out of scope

Choice, failure, recursion in the readable fragment. Two private unknowns in one atom. A case on a public input, unless it is free.

## What to report back

`doc/reports/REPORT-U3.md`, and the entry `doc/trace/U3.md`: where a definedness premise appeared; what L3's next case would need; whether the product case changed `PD`.
