# Task brief: step A11 (a `let` name two patterns deep)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/reports/REPORT-A9.md`, step A10 (`Cleap/Bridge/A10Tests.lean`, T4) and `doc/DESIGN.md` D3

**Near the root:** `Cleap/Meta/CaseTree.lean` and `Lift.lean`. Small, and lands alone among the changes that rebuild much.

## Goal and scope

`.succ (.succ n) => let k := n; .succ (two k)` is refused with a message that says to write `n`. The recursion is legal Lean, and one pattern deep the same name is accepted. Serve it.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read: `recCallArgs` (`CaseTree.lean:859`) collects the arguments of recursive calls as they are written. Which matcher closures get a sub-fuel is decided from that list, so `k` isn't recognised as the variable `n`. The two refused programs, `two` and `twoTwo`, are in `A10Tests.lean`. **Not run:** any change.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| L1 | What is resolved | A name bound by `let` directly to a variable, through any number of such names. Nothing else is unfolded: a `let` over a call or a constructor is sharing (L6), and unfolding it would copy work and choices |
| L2 | Where | In one function that both the reader of recursive calls and the later check of the argument use. Two places that resolve names in two ways are the fault to avoid |
| L3 | The emitted code | The same as for the program with `n` written, up to the names of locals. The `let` stays where it was if its name is used elsewhere |

## Tests

| Id | Test |
| --- | --- |
| T1 | `two` and `twoTwo` are lifted and answer as with `n`; their graphs are the same |
| T2 | `let k := n` with `k` in the call and in the result; `let k := .succ n; two k` (not decreasing: Lean's error); `let k := id n` (refused in the words there are now) |
| T3 | `let c := coin; …` beside it: the choice is still shared, and the count of answers is unchanged |
| T4 | In a `mutual` block, through a member two patterns deep |

## Acceptance criteria

1. No lifted program of the tree changes, by the generated files and the pins.
2. The message for what stays refused names the reason that applies to it.

## What to report back

`doc/reports/REPORT-A11.md`, half a page, and `doc/trace/A11.md`.
