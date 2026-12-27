# Step M143: what is asked and how it is judged, fixed before any request was put to the variant's clock

Question: if the rows of step M56 are read for a requested value of a sum, what does `#logic_neg_find` answer that it didn't, at what cost, and is anything lost?

Base: main 087b1f36 (#1199). Before this file was committed `Cleap/Tests/M143Tests.lean` had been written, so five requests to `sum2`, `odd` and `pinnedSum` had been answered. Nothing had been timed, and no request
to a held-out query or about Ada's hours in all had been made.

## Ways

| Way | What runs |
| --- | --- |
| `show` | `#logic_neg_show` |
| `find` | `#logic_neg_find`, unchanged |
| `sums` | `#m143_find`: `find`, and where it finds no equation for the requested value, `M143Sums.sum` |
| `find again` | the same command as `find` once more in the same turn: what chance does |

## Requests

1. **Fallbacks**: the 49 texts (37 different requests) of step M33's files that `#logic_neg_find` left to the table for want of an equation (`scripts/m138/data/typed.jsonl.xz`, reason `Outside.value`), and
   the 14 later ones (10 different). Their answers by the table were known when this was written: 36 of the 37 and 7 of the 10 have one.
2. **Others**: the other 250 texts (184 different requests). Nothing may change there, evidence included.
3. **Ada**: can she work h hours in all, h from 0 to 10, by step LU3's `adaHours`; and 7 and 9 with everything times 4 and times 10^9.
4. **Held out**: five queries of `HeldSums.lean` with sums that no step has asked, and one with a choice that stays with the table. The requested values follow a rule and aren't picked by hand: for each input the number
   below the least result, the least, the first impossible one between two results, the greatest, and the one after it.

`requests.jsonl` has the texts of 1 and 2 with the place where each stands, so that nobody needs the old files.

## What is compared, and by what

- **Truth without Lean**: all numbers are tried for the held-out queries, and for Ada `scripts/lu3/check.py` counts her plans day by day. For the fallbacks the table's certified answer is compared where there is one, and the evidence is
  replayed by itself in every case.
- **Direct gain**: a request that the search now answers and didn't. **Net gain**: one of these that `#logic_neg_find` left open. Both are reported, never one without the other.
- **Evidence**: each answer of the variant is changed in up to nine ways and is put to every other request of the same query. `summary.py` says beforehand what is valid, and the kernel must agree in both directions.
- **Time**: one Lean process and nothing else running, all four ways in turn, and which is first changes. Three repeats, medians. Only different requests. Heartbeats too, as they don't depend on the computer. The other 184
  requests aren't timed for the variant, since for them it is the same program: what is checked is that the reply is the same data. Ada's `show` and `find` take many seconds each, so she is timed at 7 and 9 only.

## Rules

- A wrong answer, a changed reply in set 2, or a verdict that differs from the replay stops the study and is reported first.
- Each request whose median with `sums` is more than 100 ms above `find` is named, with `find again` beside it.
- Worth adopting for speed or answers: said only of what was measured. Whether the command changes is Tim's decision.
- Budget: 30 minutes of timing. If it doesn't suffice, Ada's third repeat goes first.

## Changes after this was fixed

- After the first run of the fallbacks, Ada and the held-out sums, before anything was timed: the 63 fallbacks had their answers, but neither Ada's hours nor any held-out total of three numbers (or of two with one repeated in a sum of
  sums) did. The language binds an argument that is itself a sum with a `let`, and then nothing in the library takes the result for a sum (reason `Outside.form`). The rows alone, as in step M56 and in the review's
  advice, therefore can't answer "seven hours in all". `M143Flat` was added, which reads such results, and everything was run again. The queries and the requested values of the held-out set are unchanged. They are no longer
  unseen for the choice to add `M143Flat`, but nothing in it was fitted to them.
- `Total.lean` was added at the same time: Ada's question with her total as an unknown of its own and a guard that says what it is. `#logic_neg_find` can read that today.
- The first run is kept as `first` in the data.
- Of the "others" one reply changes, `twiceOnce` at 5 (`a + a + b` with `2 ≤ a` and `2 ≤ b`), from "undecided" to "excluded". That is `M143Flat`'s doing and right, so the rule that a change stops the study wasn't applied.
- The verdicts were asked twice. The first time `m143_judge` wrote down the rows of the query without `M143Flat`, so that `summary.py` compared with the wrong rows and stopped. The kernel's verdicts were the same both times.
