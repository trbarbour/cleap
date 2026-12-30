# Report: step M191 (how much a table's evidence excludes where the query has a choice)

30 December 2026 · brief: `doc/TASK-LEAN-AFTER-1440.md`, M191 (PR 1508) · base: main 9af8c368, Lean 4.36.0 · theory: `Cleap/Bridge/M191Parts.lean` · words: `M191Explain.lean` · queries: `M191Client.lean` · tests: `Cleap/Tests/M191Tests.lean` · measurement: `scripts/m191` · trace: `doc/trace/M191.md`

**All 126 answers that step M184 left open for a choice can be explained**, from the evidence that the table already has. Of 819 requests 281 have an explanation, and **none says anything wrong**, compared with trying every case without Lean.

- **The query excludes what all its alternatives exclude**, no more and no less. That is proved (`joined_iff`, `parts_ok`), and Lean's kernel computes the list of alternatives from the query itself.
- **Each guard has its number in its alternative, as in the table's reply, and its place in the query beside it.**
- Only a command for the tests has it. No public command, message, rule or default changes.

## 1. What it says

At most `low`, or at least `high`, asked for 5 at 3 and 7:

```
how much is excluded: 5 is no result. This evidence says nothing about any other number
alternative 1 of 2: none is 5 or more, by guard 1:
  guard 1: a ≤ 3
  in 2 cases:
    if a ≤ 4: none is 5 or more
    if a ≥ 5: no result, by guard 1
alternative 2 of 2: none is 5 or less, by guard 1 (guard 2 of the query):
  guard 1: 7 ≤ a
  in 2 cases:
    if a ≤ 6: no result, by guard 1
    if a ≥ 7: none is 5 or less
checked by the kernel on the query itself
```

## 2. The cases of the brief

| Case | Where | What happens |
| --- | --- | --- |
| Opposed bounds | `apart` 3 7 for 5 | Only 5 is excluded. 3 and 7 are results (`both_sides`), so more would be wrong |
| The same guard number twice | the same | Guard 1 of the one is the query's guard 1, guard 1 of the other its guard 2 (`two_places`) |
| An empty branch | `unreadSide` 5 3 for 1 | "no result" for the second alternative. The first alone decides (`joined_empty`) |
| An empty branch, with evidence about the value only | `empty` 3 for 5 | "none is 5". So less is said of the query than is true |
| A missing certificate | `apart` without its second piece | "there isn't one piece of evidence for each alternative". The same for one too many |
| A guard before the choice | `before` 6 for 4 | It is guard 1 of both, and of the query |

`places_alts` proves that each guard of an alternative is the guard of the query at its place. `place_there` proves that every guard the evidence can name has one.

## 3. The inventory of the 126

They have 252 pieces of evidence, all of which are read:

| Evidence | Pieces | How it is read |
| --- | ---: | --- |
| `valueClash` | 108 | step M177's climb, with the value's rows before the guards' |
| `valueGuard` | 95 | the same |
| `guardsClash` | 36 | step M177 |
| `outsideImage` | 8 | **new**: one row of the value contradicts itself |
| `valueTree` | 3 | step M177 |
| `guardsCycle` | 2 | **new**: one sum, each guard as often as the cycle uses it |

- **The order matters**: with `a ≤ b` and `b + 1 ≤ a` step M177's climb goes on without an end, and it never comes to the value. The table puts the value in first, and so does this step.
- **Cycles without a choice**: the same sum is accepted for 66 of the 209 answers of step M184 whose evidence is one cycle. For the other 143 the cycle isn't a sum of guards as they are written. Step M184 gives a reason for all 209 today.

## 4. The count

The requests and rules were committed before the run (`PROTOCOL.md`). 693 requests are about queries that step M184 didn't have.

| Queries | Requests | With evidence for alternatives | Explained | Can't be read |
| --- | ---: | ---: | ---: | ---: |
| Step M184's: `sides`, `readTwice`, `unreadSide`, `underOr` | 126 | 126 | 126 | 0 |
| `apart`, `empty`, `before`, `three`, `odd` | 495 | 154 | 154 | 0 |
| `boxes`, `ride` (step M180) | 198 | 67 | 1 | 66 |

- **What can't be read**: 66 pieces about a result that is a sum, `x + x`. The rows of a value are for one unknown, or one more or less. Each reply names the alternative and the reason, and says nothing of the query.
- **`PROTOCOL.md` expected `odd` to be such a case.** It isn't: with a number for the result, `2a = 2b + 1` comes to one.
- **Less than is true** is said in 201 of the 281: 111 of the 126, and 90 of the others. Mostly an alternative has no result at all here, and the table's evidence is about the one number. It is never more than is true.
- **Can the judge fail?** It noticed all 1,340 wrong explanations: 555 that say more than the alternatives have in common, 281 with one left out, 281 with two exchanged, 223 with a guard's number taken for its place.
- **A piece missing or one too many** was refused in all 562 cases.

## 5. Time

One process with nothing beside it, five rounds in turn, medians in ms.

| Requests | | The table's reply: middle, 95%, slowest | On top of it |
| --- | ---: | --- | --- |
| Explained | 29 | 190, 422, 429 | 66, 80, 111 |
| Only a reason | 20 | 96, 189, 189 | 1, 2, 2 |

One explanation takes more than 100 ms: `three` 7 for 1, with 111. Nothing that exists today gets slower.

## 6. What isn't shown

- **First unmet obligation: a result that is a sum.** It needs rows of the value for more than one unknown.
- 143 cycles that aren't one sum stay without an explanation. Some of them take exact integer bound tightening, and step M177's `no_tree` shows that no tree does that.
- An alternative without any result could be shown to have none by other evidence, and then more would be said. That would be a new search, which the brief excludes.
- **Whether `#logic_neg_show (explaining)` should say this** is a change to a public command, and Tim's to decide.

## 7. How to check it

`lake build Cleap.Tests.M191Tests` computes the explanations again and stops if one changes. For the count: build the clients that `scripts/m191/Ways.lean` imports, then `lake build` in `scripts/m191`, and `python3 scripts/m191/run.py ask DIR` (2 minutes) and `time DIR` (1 minute). `python3 scripts/m191/run.py tables scripts/m191/runs.jsonl scripts/m191/cycles.jsonl scripts/m191/times.jsonl` judges the recorded answers and prints `summary.txt`.
