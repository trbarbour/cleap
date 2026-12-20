# Task brief: step G8 (a projection in a result; two private binders at once)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-M1-R2-A2-U2-G7-P16-V17-E10-I4a.md` (its section on G7), `doc/reports/REPORT-G7.md`, and `doc/DESIGN.md` D34, D41

## Goal and scope

Step G7 generates mixed public inputs with one private binder, and refuses by name a result that projects a field and a second private binder.

Parts, in stop order:

- **G8.1** A projection of a variable bound to `free`, in a result.
- **G8.2** One operand path.
- **G8.3** Two independently allocated private binders: one simultaneous extension.
- **G8.4** Readable joint claims.

You may edit the lift, the source extraction, the pair-source emitter, `Cleap/Bridge/GraphPair.lean`, `GraphGenPair.lean`, `Binder.lean` and G7's modules. `doc/TASK-U3.md` extends `Cleap/Bridge/GraphRead.lean`; G8.4 uses what is there and adds no law to it.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| H1 | Why | `(p.1, y)` can expose a dependence on a public input that `(y, y)` hides. The projection is supported for what it expresses; the number of generator cases is a cost. |
| H2 | Scope | A projection of a variable bound directly to `free`. Lift, source extraction, goodness and legality are delivered together, with typing, key and graph tests. Anything else keeps its named refusal. |
| H3 | Demand | Observing one field never forces the whole pair. An ignored second field that is partial stays unobserved at the source level; a test shows it. |
| H4 | Operand path | One path for atom operands; the older path over every field is retired after a specialisation lemma and the old cancellation tests pass on the new path. |
| H5 | Simultaneous extension | For private binders allocated independently: one realisation composed from their disjoint footprints, with the three conditions as three premises (public agreement, earlier observations preserved, final membership of the domain), and a lemma relating the construction to the ordered source bindings. |
| H6 | Sequential stays | Where a later private binding depends on an earlier result, the sequential extension is used. The generator chooses by dependence, and records which. |
| H7 | Absence isn't coverage | A2's contradiction proves absence at an input. Positive coverage for two private binders has its own realisation argument; neither is derived from the other. |
| H8 | Joint claims | The readable input is derived from binder data in source order, and the record of step E10 is reused. A joint graph is emitted and useful where no arithmetic restatement exists; it is labelled as the joint form. |
| H9 | Still refused | Fields from two different pairs in one atom; a third private binder. By name. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| C1 | Generated soundness and coverage for `let p := free; let y := free; atom!(p.1 ≤ y) &> (p.1, y)`, `p` public | Required for G8.1 |
| C2 | H4's specialisation lemma | Required for G8.2 |
| C3 | H5's rule, and generated claims for one query with two private numbers constrained against a public one | Required for G8.3 |
| C4 | H5's lemma to the ordered bindings | Required for G8.3 |

## Tests

| Id | Test |
| --- | --- |
| T1 | Both fields on unequal data (`(p.1, y)` and `(p.2, y)` differ at a concrete input); a repeated field `(p.1, p.1)`. |
| T2 | H3: a source-level derivation with the second field partial. |
| T3 | `G7Regressions.t2` (public agreement kept, an observed private number changed): still refused, now also on the simultaneous rule. |
| T4 | Two private binders where the second depends on the first: the sequential form is chosen (H6). |
| T5 | Mixed public inputs in both orders with the projected result, against a hand target for one order. |
| T6 | G7's hand-target comparisons, unchanged. |

## Acceptance criteria

1. A minimal importing client requests each new shape through the public commands.
2. Axioms: at most `propext`, `Quot.sound`.
3. One operand path in the tree at the end, or the report says what kept the old one.

## Out of scope

Negative requests on these shapes. Nested pairs. A Boolean input.

## What to report back

`doc/reports/REPORT-G8.md`, and the entry `doc/trace/G8.md`: what the projection cost in each of the four deliveries of H2; whether dependence (H6) is decidable from the term; what a third private binder needs.
