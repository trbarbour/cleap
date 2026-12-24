# Task brief: step V28 (the matcher, written and compared)

24 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/reports/REPORT-V27.md` (section 7), [the review of the Lean work](REVIEW-LEAN-THROUGH-413.md) (V27) and `doc/DESIGN.md` L20, D34, Q25

**Near the root:** none. The validator changes, so it waits for a gap in the queue.

## Goal and scope

Since step V27 the validator writes a unit's arm from its term and compares. The arm calls a matcher, and that the matcher runs a continuation once is still the class's own check. A matcher that runs the selected arm twice gives the same values, and the arm that calls it is the right one. So the check decides alone, and nothing behind it would notice.

Parts, in stop order:

- **V28.1** The class writes the matcher, and the validator compares.
- **V28.2** The controls, with the class's old check left out in a test.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read, and nothing was run. `checkMatcher` (`V21Read.lean`) compares the equations of the matcher's level `M.G` and of its fuel level `M.L` with those of two classes, term for term. `V27Write.write` emits the whole arm, so the matcher's **application**, with its scrutinee and the order of its two continuations, is compared already. What isn't is the matcher's **body**. The lifter writes one matcher for a Boolean.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| U1 | What the class hands over | The expected bodies of `M.G` and `M.L`, as closed terms made from the two names and the types alone. The writer doesn't look at the matcher's body |
| U2 | Who compares | The validator, with the function of step V27: one expression, up to the names of bound variables, metadata, and the mark that makes a `let` print as `have`. No reduction |
| U3 | What is read | The unfolding equations, every arm of them: the two values, and choice, failure, hole, guard and cut. An arm that is missing or one too many is a refusal |
| U4 | The class's check | Stays, and gives the better reason. It is no longer trusted when V28.2 shows that the comparison refuses everything that it refuses |
| U5 | The arm's application | Tested here by itself, since it is now half of the argument: another scrutinee, and the two continuations exchanged |
| U6 | The list of what is trusted | Written out in the report, before and after: the writer of the arm, the writer of the matcher, the class's checks of the other arms and of the fuel level, and what the class states of a unit |
| U7 | Events | Those of the term's evaluator (`V27Runs`). They aren't the events of step C6: a call here needn't open a choice, and reading a shared choice again runs nothing. The report doesn't call the two by one name |

## Tests

| Id | Test |
| --- | --- |
| T1 | The matcher that runs its first arm twice: equal values, two ticks, and refused by the comparison with the class's check bypassed |
| T2 | The same for the second arm; for both arms exchanged; for an arm that runs under a choice only |
| T3 | An application with another scrutinee, and one with its continuations exchanged: refused by the comparison of the arm |
| T4 | A fuel level that calls the matcher's level twice, or hands it another level |
| T5 | The pins of `V24Exception` stand: the four units keep the exception, and no other gains it |

## Acceptance criteria

1. No verdict on a unit of the tree changes.
2. Axioms at most `propext` and `Quot.sound`.

## Out of scope

The other arms and the fuel level of the unit itself, which stay on the list by name; other classes; a cost of compiled code.

## What to report back

`doc/reports/REPORT-V28.md`, `doc/trace/V28.md`.
