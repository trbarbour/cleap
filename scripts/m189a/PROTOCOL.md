# Step M189A: the second search in `(changing := x)`, fixed before the run

Tim chose on 30 December 2026 that `#logic_neg_find (changing := x)` uses the plain reply's second search too. Step M189 measured it for queries with alternatives only, but queries without them ask the same questions (`M167Seek.Question.ask`). So this step looks at those first.

Both sides are the command itself, in two worktrees: `before` is this branch's base with steps M188A, M193A and M194A, and `now` has step M189A too.

## Requests

1. **`any`**: step M189's 56 desks (`scripts/m189/desks.in`), each with **only its hard offer**, so there is no alternative. The guards that need a long search don't know the inputs `need` and `cap`; the offer also wants `need ≤ 5` and `cap ≥ 2`. Three inputs, (8, 4), (8, 1) and (4, 1), and a line about each of the two names: 336 lines. The plain reply is "no result" each time.
2. **`value`**: the same desks at (8, 4), asked for one number, with a line about each name: 112 lines. The number is the one that the command brings at (4, 4), or 7 where it brings none (`wanted.in`, written once by `draw`).
3. **`recorded`**: the requests of steps M180A and M188A again, on both sides: 336 requests about queries with alternatives, and 1,109 about one number. `scripts/m167a/check.py` asks step M167's, which have only answers without an open search.

## Judging

Without Lean. A desk's hard guards can hold, can't, or nobody knows it. This decides every answer of `any` and `value`. Where nobody knows it, some answer has to fit all lines of the request on both sides. Each changed line of `recorded` is judged by the program of its own step, which counts every case.

A direction that changes is one of these: newly exact; newly proved that no number helps; a bound that is new or better; LOST, that is weaker than before.

## Times

The command as a whole, for `any` and `value` at (8, 4), one process, nothing else running, three repeats with the sides in turn, medians.

## Rules

- **Stop and tell Tim** if a line is wrong or something is lost.
- Each line that is more than 100 ms slower is named.
