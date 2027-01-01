# Report M214: how much is excluded where the result of a query without a choice is a sum

31 December 2026 · brief: `doc/TASK-LEAN-AFTER-1570.md`, M214 · base: main d9903a84 · trace: `doc/trace/M214.md` · protocol: `scripts/m214/PROTOCOL.md`

## 1. Result

- **329 of 352 recorded sums with evidence are explained now**, by a private command, `#m214_show`. Today `#logic_neg_show (explaining)` gives only a reason for each of them. No explanation was wrong.
- **There is almost nothing new in it.** A query without a choice is a query with one alternative, so the readers and the theorems of steps M191 and M201 do it all.
- **An explanation takes 63 ms** in the middle and 138 at most, on top of a reply of 100 ms, and only on request. Three of 31 took more than 100 ms.
- **Names are stopped by the table, not by the explanation.** A query without a choice whose result has a name in it gets no evidence at all.

`x + y` with `1 ≤ x ≤ 3` and `y ≤ 1`, asked for 5 (`M214Tests`). Today the last line is "the evidence goes over the numbers that give this one value, so it is about no other":

```text
how much is excluded: no result is 5 or more
by guards 2 and 3 alone:
  guard 2: x ≤ 3
  guard 3: y ≤ 1
in 3 cases:
  if y ≤ 1 and x ≤ 3: none is 5 or more
  if y ≤ 1 and x ≥ 4: no result, by guard 2
  if y ≥ 2: no result, by guard 3
checked by the kernel on the query itself
```

`x + x` with the same guards about `x`, asked for 5: "5 is no result. This evidence says nothing about any other number", with the cases `x ≤ 2` and `x ≥ 3`.

## 2. Which sums have evidence

Step M184's 2,145 requests, and 702 new ones about six queries (`M214Client`):

| Evidence | Recorded | Explained now | New | Explained now |
| --- | ---: | ---: | ---: | ---: |
| `fibreCover`, about `x + y` | 275 | 252 | 87 | 87 |
| `outsideImage`, an odd number for `x + x` | 50 | 50 | 36 | 36 |
| `valueClash`, a guard clashes with the value | 16 | 16 | 0 | 0 |
| `valueGuard`, the one number fails a guard | 11 | 11 | 17 | 17 |
| **Sums together** | **352** | **329** | **140** | **140** |
| `guardsCycle`, about guards alone | 209 | 66 | 0 | 0 |
| `guardsTree` with a cycle | 11 | 0 | 0 | 0 |

What the table says of each new query, 117 requests for each:

| Query | Result | Explained today | Now also | A reason | No evidence |
| --- | --- | ---: | ---: | ---: | ---: |
| `double` | `x + x` | 0 | 53 | 39 | 25 |
| `pair` | `x + y` | 4 | 87 | 0 | 26 |
| `renamed` | `x + same`, where `same` is `x` | 0 | 0 | 0 | 117 |
| `total` | a name for `x + y` | 0 | 0 | 0 | 117 |
| `triple` | `x + y + z` | 65 | 0 | 0 | 52 |
| `thrice` | `3x`, through a name | 0 | 0 | 0 | 117 |

- **Names**: with a choice the table puts the value of a name in its place, and without one it doesn't. The reader has no such limit: with evidence written by hand, `x + same` gets the explanation of `x + x` (`M214Tests.same`, `renamed_excluded`).
- **`triple`** is explained today where the guards alone contradict one another. The table has no evidence about its value.
- The 39 reasons of `double` are absence rules, which have no guards to add up.
- Requests without evidence include those that have a result.

## 3. How it works

`M214Explain.oneOf` takes the evidence as that of one alternative, and `M191Explain.explained` does the rest. It has one more argument for that. The kernel checks `M201Sum.pieces_ok` or `M191Parts.none_ok`, which are about the query as it was written. The words are step M184's, without "alternative 1 of 1".

It is only asked where step M184 has a reason and no explanation (`more`, a new argument of `M184Explain.explanation`, that the public command doesn't use). So a request that is explained today can't get other words.

**Another design** was a theorem for one term without the list of alternatives. It would save the kernel a short computation, and would need a second copy of the reader, the check and the words.

## 4. Evidence

- **Wrong: 0.** Each of the 535 explanations (329 and 140 sums, 66 cycles) was read back by step M184's judge. It looked for results without Lean: with all guards, with the named ones alone, and for 195 with an unbounded unknown farther away. No number that is said to be excluded is a result, each named guard is the query's, and the cases cover every choice of numbers once.
- **Other words: 0** in the 2,312 requests that aren't explained now for the first time.
- **Evidence missing or there twice** gives no explanation, 535 of 535.
- **The judge notices wrong explanations**: 162 of 162 that claim a side for one number, 464 of 464 with a changed case, 232 of 232 with two guards exchanged, 296 of 342 with the other side. The 46 others have no result on the other side, so what they say is true too.
- **Less than is true**: 152 of the 469 sums. In 131 one side is named and there is no result at all; in 21 only the number is named and one side of it is empty. For 26 more the search has no end, so it isn't known. The explanation says what this evidence shows, as in step M201.

## 5. Times

59 requests, five rounds, one process alone; milliseconds.

| Requests | Reply | Explanation today | This one | 95 of 100 | Slowest |
| --- | ---: | ---: | ---: | ---: | ---: |
| 31 explained now | 100 | 2 (only a reason) | 63 | 126 | 138 |
| 15 with a reason in both | 447 | 2 | 4 | 4 | 4 |
| 11 without evidence | 121 | 1 | 1 | 1 | 1 |
| 2 explained today | 122 | 34 | 31 | 31 | 31 |

**Over 100 ms**: `M7Client.capped` 0 1 for 8, 138; `M6Client.parity` 6 for 9, 126; `M6Client.coins` 3 for 6, 125. Without the word `(explaining)` nothing changes.

## 6. What is still not explained

- **23 sums** (`coins` 7, `together` 16): a guard bounds the whole sum, such as `k ≤ a + b`, and the value is below it. Adding the two rows shows it at once, but the readers raise one least number at a time and don't try that.
- **143 cycles** that aren't one sum of guards, and 11 trees with a cycle. Step M191 has the reason.
- **Names without a choice**, since the table has no evidence. That would be a change to the table's rules.

## 7. Recommendation

`#logic_neg_show (explaining)` should use this, as it does steps M191 and M201 for a choice. It is a small change to a public command, so it is a question for Tim.

## 8. To repeat it

`lake build Cleap.Tests.M214Tests` computes the explanations again. For the count: `lake build` in `scripts/m214`, then `python3 scripts/m214/run.py ask DIR` (6 minutes, four processes) and `time DIR` (1 minute). `python3 scripts/m214/run.py tables scripts/m214/runs.jsonl scripts/m214/times.jsonl` judges the recorded answers and prints `summary.txt`.
