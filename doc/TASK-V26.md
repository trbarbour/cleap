# Task brief: step V26 (evidence as one checked result, before a rule for lists)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-LEAN-THROUGH-373.md` (section 4), `doc/reports/REPORT-V25.md` (sections 2 and 5), `doc/NOTE-G3-LIFTER.md` and `doc/DESIGN.md` Q25, L20

**Near the root:** none if it stays in `Cleap/Bridge/V24*.lean`, `V25*.lean` and new `V26*.lean`. A change in `Cleap/Bridge/PairTarget.lean` is expected in V26.1, and makes it a change near the root.

## Goal and scope

Step V25 settled who may lift the refusal G3. One decision is still trusted: the statement of what has to be proved. A good proof about the wrong call sites would license the wrong transformation. And a rule that pairs a recursion over a list will need the term, the table and the sites, which today it would have to take apart from a theorem's type a second time.

Parts, in stop order:

- **V26.1** Validation returns one checked result.
- **V26.2** The attacks on it.
- **V26.3** Two tests for step P24.

The rule for lists itself isn't in this step.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read on `main` at `2be9ca4b`; nothing was run.

- `V24Decide.decideUnit` returns the term and the table it found. `G3Exception.proved` keeps only a theorem's name.
- `obligation` is trusted, with the readers under it. `evidence` isn't. The checker is taken from one module, and what it leaves in the state is undone.
- An obligation has to mention the level. That catches a slip, and is no defence against a statement that is too weak.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| K1 | The result | One structure: the unit's identity, the term, the table, the sites in order, the statement and the theorem's name. Its constructor is private to the validator's file, so holding one means that validation made it |
| K2 | How it is filled | From the unit as the validator read it. The statement is built from these fields and compared with the theorem's type. The fields are never read back out of the type |
| K3 | How long it is good for | For the environment that it was made in. A rule that emits asks again in the environment where it emits. The result doesn't cross a module |
| K4 | Classes of units | One dispatcher, and one statement for each supported class. A unit that fits no class is refused, and one that fits two is an error of the dispatcher. `List.filter`'s class is the only one now |
| K5 | The ordinary comparisons | They stay independent of the exception (V25, H1), and don't see the new structure |

## Tests

| Id | Test |
| --- | --- |
| T1 | The four units of step V24 keep their exception, and no other level gains it |
| T2 | A valid theorem offered to a unit with the same printed name and one changed site; with two sites exchanged; with a binder that shadows another; in an environment where a callee has another body. Each is refused, or the obligation is built anew and proved |
| T3 | A mutant of the obligation that drops one site: the review's danger. Show which check catches it. If none does, say so, and what would |
| T4 | For step P24: two guarded calls that are written the same and bound apart don't share their keys. The one that is read twice does |
| T5 | For step P24: a proof attempt that fails leaves no assignment for the next. A failing attempt first and a good one after give the evidence of the good one alone |

## Acceptance criteria

1. No program's acceptance changes, and no pinned verdict moves.
2. What is trusted is written down as in REPORT-V25 section 2, and is no more than before.

## Out of scope

The rule for a recursion over a list; other classes; `Lift.lean`.

## What to report back

`doc/reports/REPORT-V26.md`, `doc/trace/V26.md`: the answer of T3, and what the rule for lists can now take from the result.
