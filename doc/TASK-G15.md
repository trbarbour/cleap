# Task brief: step G15 (a match on a free pair, and atoms without a pair)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/reports/REPORT-G14.md` section 9, `doc/REVIEW-I13-I14-I15-V24-P23-A9-G14-M8.md` (section 5), and `doc/DESIGN.md` D34

**Near the root:** `Cleap/Meta/PairGen.lean` and `PairEnvEmit.lean` perhaps; say so when opening. **After stage A of step I17.**

## Goal and scope

The natural way to use an unknown pair is to match on it: `let p := free; match p with | (x, y) => atom!(x ≤ y) &> (y, x)`. The generators refuse it, as “a pair below a choice”. Eleven of the programs scanned in step G14 meet that refusal. Narrowing a pair is formally a choice, but one with a single alternative.

Parts, in stop order; the two are independent:

- **G15.1** A match on a free pair, before a guard.
- **G15.2** An atom over numbers where no operand is a field of a pair.

You may edit `Cleap/Bridge/PairGen*.lean`, `GraphGen*.lean`, `GraphDecide.lean`, the two files above, `G12Table.lean`, and new `Cleap/Bridge/G15*.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read: a projection of a free pair in a field is read already as an opening of the pair (step G8.1), and the operand reader of step G7 knows numbers, inputs and unknowns. **Not run:** either part.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Y1 | What is recognised | A match on a bound free variable of a type with one constructor, with the evidence that this node is the narrowing of that variable: its identity, and the table that gives the one alternative. The shape “a choice with one branch” alone isn’t enough, since a program can write one. |
| Y2 | The opening | Once. The two fields are bound once, with the identities that the program gives them, and the guard and the result read those. Two reads of the pair don’t open it twice. |
| Y3 | Demand | Matching demands the outer constructor. A pair that fails gives failure, though no field is read; a field that fails and isn’t read doesn’t. |
| Y4 | A real choice before a pair | Not served here. If it is ever, the side taken stays common to both fields. Its refusal keeps its words, and is now distinct from Y1’s case. |
| Y5 | Atoms (G15.2) | The environment for numbers is used when there is no projection. Constants, public inputs and private unknowns are operands by the same reader. A guard over constants only is evaluated, and both outcomes are served. |
| Y6 | Independence | A guard’s truth doesn’t depend on whether a pair stands near it. The same guard with and without an unread pair beside it has the same graph. |
| Y7 | No obligation | A query without a supply needs no key consistency. Say it where the user asks, and test the order of requests: graph then claims, claims then graph, and each twice, for one unit. |
| Y8 | Not now | The empty graph of a field that fails (P3 of the report). When it comes, emptiness is stated for the observation made, and failure at the root is another case. |

## Tests

| Id | Test |
| --- | --- |
| T1 | The program above: graph, claims, a member and a value excluded, with the fields exchanged or not. |
| T2 | A mutant that opens the pair twice, and one that exchanges the fields in the result only: refused. |
| T3 | `match failed with`, and a pair whose unused field fails. |
| T4 | Two pairs, allocated separately, each matched: four unknowns. |
| T5 | `(0, 0)` or `(1, 1)` by a coin before the match: refused in Y4’s words, and in no path of any reader does (0, 1) come out. |
| T6 | A choice with one alternative written by hand: not taken for a free pair. |
| T7 | `atom!(1 ≤ 2)` and `atom!(2 ≤ 1)` before a result; a constant beside an unknown; two binders with the same name, one hiding the other. |
| T8 | The table of step G12, with its expected message. Rows only gain columns, or the report says why. |

## Acceptance criteria

1. The scan of step G14 is made again, and the programs that are served now are named, with the reasons of the rest.
2. No program that was served changes its graph.

## Out of scope

A real choice before a pair, atoms over two pairs, and lists.

## What to report back

`doc/reports/REPORT-G15.md`, `doc/trace/G15.md`.
