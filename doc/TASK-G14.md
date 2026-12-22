# Task brief: step G14 (closed pairs: numerals in fields, and evidence without unknowns)

22 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I12-V23-P22-G13-M7-A8.md` (section 2, G13 P1 and P2), and `doc/DESIGN.md` D34, D32

**Near the root:** none expected. `Cleap/Bridge/PairGen*.lean`, `GraphGen*.lean`, `GraphDecide.lean`, the goodness and typing generators downstream of `Connect`. If `Cleap/Meta/PairGen.lean` must change, say so when opening.

## Goal and scope

Of the 40 kinds of query in the table of step G12, 28 have every column. Of the other twelve, seven are closed pairs and five are numbers. Three of the pairs miss for the smallest of reasons: a field is a numeral and the rule wants an unknown there. Three of the numbers have no private unknown at all, and the generators for goodness, typing and discovery expect one.

Parts, in stop order:

- **G14.1** A numeral in a field of a pair.
- **G14.2** Evidence for a closed program without unknowns.
- **G14.3** The four other closed pairs: each refused by its own cause.
- **G14.4** The two public numbers that remain.

You may edit the modules above, `G12Table.lean` for its message, and new `Cleap/Bridge/G14*.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read in `Cleap/Bridge/G12Table.lean` at `822cc30`. The closed pairs without all columns:

| Private binding | Guard | Reason given now | Belongs to |
| --- | --- | --- | --- |
| none | no | "the construct `succ` in a field" | G14.1 |
| deterministic | no | "the shared binding 1, whose term is `succ`, is not recognised" | G14.1 |
| deterministic | yes | the same, "beside an atom guard" | G14.1 |
| none | yes | "an atom guard whose condition is `atom`" | G14.3: a guard over no variable has to be evaluated |
| choice | yes | "a pair below a choice" | G14.3: the choice comes before the pair |
| always failing | no | "a read of the `failed` binding 1" | G14.3: demand on something that fails |
| always failing | yes | "the program at the root is `Prod.L.fail`" | G14.3: no pair is left |

The three closed numbers of G14.2 say "the query has no generated goodness and typing". **Not run:** any of the proofs.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Y1 | A constant field | An equality between the observed field and the constant. No unknown is introduced for it, and none appears in the graph. `succ^k` of a shared deterministic binding is the same number in each field that reads it. |
| Y2 | No dummy variable | Not for these three and not for the other four: it would give each of them a graph that hides its cause. |
| Y3 | The point | Decided by comparing the constants and evaluating the guard. |
| Y4 | No unknowns | The empty private context is a case of the generators and not an exception outside them. Goodness and typing don't ask that there be a result: the failing program has both. Discovery for it says that nothing has to be found. |
| Y5 | The four others | Each reason names its cause in the words of the table's last column. None is served here. |
| Y6 | The public numbers | Separate the side condition that isn't closed by `rfl`, prove it by weakening or independence of the input where that holds, and keep the public input in the interface, as step A8 does. |
| Y7 | The table | It is a regression test and no percentage of anything. Rows only gain columns, or the report says why. |

## Tests

| Id | Test |
| --- | --- |
| T1 | A pair of two equal constants, and of two different ones, each at the right point and at a wrong one, in each field. |
| T2 | A shared deterministic successor in both fields: the point where the fields differ is excluded. |
| T3 | The same with a guard that holds, and with one that can't. |
| T4 | `(1, y)` with `y` unknown: one field constant and one not. |
| T5 | G14.2: `succ zero`, a deterministic binding, and `failed`: certified, sound, covered, correct; for `failed`, that there is no result. |
| T6 | G14.3: the four messages. A mutant that treats a failing field as an arbitrary number is refused. |
| T7 | The table's expected message. |

## Acceptance criteria

1. The three rows of G14.1 with every column, through the public commands and without a hand proof. The three of G14.2 likewise.
2. Axioms: `propext`, `Quot.sound`.
3. The queries of earlier steps are unchanged.

## Out of scope

A ground guard, a choice before a pair, a failing field, as programs that are served.

## What to report back

`doc/reports/REPORT-G14.md`, `doc/trace/G14.md`: the table, and which of the four causes has a user's program behind it.
