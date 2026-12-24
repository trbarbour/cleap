# Task brief: step G17 (projections, and an unknown behind a guard)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/reports/REPORT-G16.md` (section 7), [the review of the Lean work](REVIEW-LEAN-THROUGH-399.md) (section 3) and `doc/DESIGN.md` D27, D34, D41

**Near the root:** G17.1 touches `Cleap/Meta/Lift.lean`; lands alone. G17.2 touches the emitter of pair graphs.

## Goal and scope

A user writes `(q.2, q.1)`, and is told to open the pair with `match`. And `let q := free` after a guard has no graph.

Parts, in stop order:

- **G17.1** A projection of a pair variable, wherever a value may stand.
- **G17.2** A private unknown that is bound behind a guard.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run on 4.36.0:

| Program | Today |
| --- | --- |
| `let p := free; (p.2, p.1)`, and with `atom!(1 ≤ p.1) &>` before the pair | lifted (the open projections of step G8) |
| `(q.2, q.1)` with `q` a parameter | refused: “projection is an atom operand only” |
| `let p := (zero <\|> succ zero, zero); p.1` | refused, in the same words |
| `match q with \| (a, b) => (b, a)` | lifted |
| `let p := free; atom!(1 ≤ p.1) &> let q := free; (p.1, q)` | lifted. Its graph is what is refused, as REPORT-G16 says |

So G17.1 is narrower than the report suggests: the open projections exist, and only a variable bound directly to `free` may use them. `Prod.L.fstO` is defined for every pair term already.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| E1 | Meaning | `q.1` is `match q with \| (a, _) => a`, at the place where it stands. The source's reader gives it this meaning, and the lift is proved against it |
| E2 | Demand | The pair is demanded up to its constructor, and the selected field as far as it is used. The other field isn't demanded |
| E3 | Sharing | Both projections read one variable, so a choice in it has one identity. A projection never makes a second computation of the pair: that would keep the simple examples right and lose the correlation |
| E4 | Of what | A variable. A projection of an expression binds it first, by `let`, as the source does with other operands. If that isn't small, it stays refused with words that say so |
| E5 | In an atom | The operand keeps its form that opens nothing (`fstP`). The two are never rewritten into each other |
| E6 | The unknown behind a guard | Bound at its place in the text: a layer between guards, with evidence that its identity is fresh and that it is in scope behind the guard only. Its supply is the one that it has now |
| E7 | What isn't an argument | That `∃` moves across `∧` in the final graph says nothing about demand or supply. The proof is about the layered program |
| E8 | The rule | The layers of step G16 get one more kind. No rule by a count, and no second list |

## Tests

| Id | Test |
| --- | --- |
| T1 | `(q.2, q.1)` for a parameter, a pair with a choice in a field, and a choice between two pairs. For the last the results are the two pairs exchanged, and not four |
| T2 | `q.1` where the second field fails, and where it runs out of fuel: the first field is given |
| T3 | `(q.1, q.1)` with a choice in the first field: one choice. The mutant that computes the pair twice gives four, and is refused |
| T4 | `(q.2, q.1)` where one field fails: no result |
| T5 | Projections and the `match` they stand for: the same graph, and the same keys or a proof of the same results |
| T6 | An unknown behind a guard that fails: no result, and nothing of the unknown is looked at. Behind two guards; between them; with the name of an outer one |
| T7 | An unknown behind a guard that is part of the result. Its mutant in front of the guard: the report says which statement tells the two apart |
| T8 | The scan of step G14 again: what is served now, and no graph lost |

**Added on 24 December,** after [the review of the Lean work](REVIEW-LEAN-THROUGH-413.md). T9 to T11 belong to G17.2, and T12 follows when G17.1 and A12 are both on `main`, with the owner of this step.

| Id | Test |
| --- | --- |
| T9 | `let q := free; (q.2, q.1)` in the plain route, with its source theorem (D1 of the report). A choice between two pairs keeps its fields together, and a choice in a field that nobody reads isn't demanded |
| T10 | A guard that fails, before a fresh unknown: the unknown is never demanded. A guard that holds and an unknown that is used twice behind it: one identity, in scope behind the guard only. Shown on the layered program (E7) |
| T11 | `IsField` holds from fuel 1 on. At fuel 0 an unknown pair can cut the `match` and not the projection, and the `match` lists one more alternative, which fails. So a statement of equal results names its fuel, and none of equal programs is drawn from an equal graph |
| T12 | An applied `fun` whose body binds the same name again inside, with a projection in an argument that isn't recursed on. Its supply, the identities of its choices and its graph are those of the program with the variable written. `(id n) \|> fun k => f k` stays refused |

## Acceptance criteria

1. No program that is lifted now changes its code.
2. The graphs that exist don't change.

## Out of scope

`=:=` beside a guard. It gives an unknown a value, so it needs a layer that relates the state before to the state after, with proofs of what later guards read, of aliases, and of failure. That is a step of its own (G18), and it starts from the three refused programs `P11Alias.m6`, `m7` and `m8`. An atom over two pairs.

## What to report back

`doc/reports/REPORT-G17.md`, `doc/trace/G17.md`.
