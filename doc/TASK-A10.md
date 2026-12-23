# Task brief: step A10 (refusals in the user’s words: lists, and a match inside a branch)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/reports/REPORT-A9.md` section 6, `doc/REVIEW-I13-I14-I15-V24-P23-A9-G14-M8.md` (section 4), and `doc/DESIGN.md` Q26

**Near the root:** yes: `Cleap/Meta/CaseTree.lean`. One pull request. **After stage A of step I17.**

## Goal and scope

Step A9 tells the author of `fib` that two calls are at different depths, which call, and why this isn’t served. The same recursion over a list, and a recursion that goes through a match inside a branch, still get a refusal about the shape of the generated level.

- **A10.1** The refusal for lists.
- **A10.2** The refusal for a match that isn’t part of the case tree.

You may edit `CaseTree.lean`, the message in `Lift.lean`, their tests, and new `Cleap/Bridge/A10*.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read: `shortCalls` follows a field only if its constructor is the successor and has one field, and it doesn’t look into a match outside the tree. **Not run:** a list program of this kind.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Z1 | The walk | It follows the recursive field of a constructor. With several recursive fields, as in a tree, it follows none and says nothing new: the present refusal stands. |
| Z2 | The other fields | A call on `x :: xs` where the branch had `x :: xs` is a call on the original tail. With another head it is a call on a new list, which isn’t a sublist: another refusal, in other words. The heads are compared as the source’s own binders. |
| Z3 | A match inside a branch | Say which predecessor the generated level doesn’t have, by the name that the user gave it. |
| Z4 | The suggestion | “Write the pattern in one” only where that keeps what is demanded and when. If the match stands under a constructor or in an argument that may not be read, moving it out would force it. Then the message gives the reason and no suggestion. |
| Z5 | An alias | A predecessor that the level has, hidden by a `let`, is served or refused as it is without the `let`. |
| Z6 | Acceptance | No program is accepted that wasn’t, and none is refused that wasn’t. |
| Z7 | Not now | A general law for two calls at one argument (P3 of the report): one program would gain, and a callee that has no supply can still be given arguments that allocate. |

## Tests

| Id | Test |
| --- | --- |
| T1 | A recursion on `xs` and on `x :: xs` from `x :: y :: xs`; the same with the other head; with two element types. |
| T2 | A tree with two recursive fields: the present message, word for word. |
| T3 | `fib` with the second pattern in a match inside the branch: Z3’s message with Z4’s suggestion. The same under a constructor whose field isn’t read: no suggestion. A program shows that the suggested form would there force a failing argument. |
| T4 | Z5, with one alias and with two. |
| T5 | The messages of step A9, unchanged. |

## Out of scope

Serving any of them.

## What to report back

`doc/trace/A10.md` with the messages; no report unless something surprises.
