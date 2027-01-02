# Report M218: a guard about a whole sum

1 January 2027 · brief: `doc/TASK-LEAN-AFTER-1635.md`, M218 · base: main b89a8f2a · trace: `doc/trace/M218.md` · protocol: `scripts/m218/PROTOCOL.md`

## 1. Result

- **All 23 sums that step M214 left with only a reason are explained now**, by a private command, `#m218_show`. With them go 305 of 312 new and held-out requests whose evidence has only a reason today.
- **Nothing was wrong and no other reply changed**, in 4,299 requests.
- **An explanation of the 23 takes 57 ms** in the middle and 82 at most, where the reason takes 4. The reply itself takes 87. It is only made on request.
- **The same evidence can't say what two guards exclude together.** That is the first thing still missing (section 6).

`a + b` with `k ≤ a + b`, where `k` is 3, asked for 2. Today the last line is "the evidence goes over the numbers that give this one value, so it is about no other":

```text
how much is excluded: no result is 2 or less
by guard 1 alone:
  guard 1: 3 ≤ a + b
checked by the kernel on the query itself
```

Asked for 3 there is no evidence, since 3 is a result, and nothing is said.

## 2. The 23 sums

| Query | Guard | Requests | Evidence |
| --- | --- | ---: | --- |
| `M7Client.together` | `k ≤ a + b` | 16 (`k` 1, 2, 3, 4 and 6, each value below it) | `fibreCover` naming that guard |
| `M6Client.coins` | `k = 2a + 3b` | 7 (`k` 1, 2, 3, 4 and 6) | `fibreCover` naming that guard |

The evidence lists every way to share the value out between `a` and `b`, and names the guard that fails for each. In all 23 it is one guard for all ways. Each row of the count, by kind of evidence:

| Requests | With evidence about a sum | Explained today | Explained now | A reason |
| --- | ---: | ---: | ---: | ---: |
| Step M214's 2,847 | 648 | 625 | 23 | 0 |
| New, 612 | 164, and 17 with a choice | 0 | 157 and 17 | 7 |
| Held out, 840, ten drawn queries | 315 | 184 | 131 | 0 |

The 625 are step M214's 329 and what the command could do before. Of step M214's requests 259 others keep a reason (absence rules and cycles of guards), and 1,553 have no evidence.

## 3. How it works

`k ≤ a + b` says nothing of `a` alone, which may be 0. The readers of steps M191 and M201 raise one unknown at a time, so they can't use it. But adding the guard to "the value is at most 2" gives `3 ≤ 2` at once.

`M218Joint.jointTree` does that. For each guard that the evidence names, and for each side of the value, it tries a few pairs of multipliers: each part alone, and for each unknown the pair that cancels it. The sum is then checked by `M201Sum.pieces_ok`, step M201's theorem, which doesn't trust the reader.

What is proved (`M218Joint`):

- **`weights_complete`: no other multipliers are needed.** If any two non-negative multipliers make the two rows contradict one another, one of the pairs tried does. So for `2a + 3b` or `a + 2b` nothing is lost by the short list.
- **`joint_found`**: wherever a named guard and one side of the value are enough, the reader finds a tree, and it passes the check.
- **`whole_sum`**: what a guard "`t` times the result's unknowns is at least `k`" means, for any coefficients. So also for an unknown that is used twice, and for a multiple of the guard.

It is asked only where today's readers have no explanation (`M218Joint.tree`).

**Another design** would divide the guard by its common factor and compare it with the result term by term. It is shorter, but misses guards whose coefficients aren't the result's, such as `coins`, and `k ≤ a + 2b`, where half of `k` is enough.

## 4. Tests that the brief names

| Test | Outcome (`M218Tests`) |
| --- | --- |
| `a + b ≥ 3` at 2 and 3 | 2: "no result is 2 or less". 3: no evidence. `at_three`: no multipliers exist |
| arguments swapped, `b + a` | explained |
| a multiple, `3k ≤ 2a + 3b + a` | explained |
| a strict guard, `k < a + b` | explained, one number further |
| an unknown used twice, `a + (a + b)` | the table has no evidence, so nothing is said. Proved by `whole_sum`, with evidence written by hand (`none_below`) |
| a wrong coefficient | `multipliers`: 2 and 1, 1 and 2, 0 and 1, and two negative ones are refused |
| a guard in one alternative only | the other alternative is explained by its own guard, and only what both exclude is claimed |
| evidence missing, or there twice | no explanation, 328 of 328 |

## 5. Evidence

- **Wrong: 0.** Each of the 328 new explanations was read back and judged without Lean by the judges of steps M184 and M191: no number said to be excluded is a result, with all guards and with the named ones alone.
- **As much as is true**: in 319 of 328. In the other nine there is no result at all, and one side is named.
- **The judge notices wrong explanations**: 378 of 379. The one other claims the other side where there is no result at all.
- **Other words: 0** in the 3,971 requests that aren't explained now for the first time.
- **Expected otherwise**: that some drawn queries with two guards would be left. None was.

46 requests, five rounds, one process alone; milliseconds, middle and slowest:

| Requests | Reply | Today's explanation or reason | This one |
| --- | ---: | ---: | ---: |
| the 23 | 87, 136 | 4, 6 | 57, 82 |
| 23 that are explained today | 103, 210 | 76, 154 | 76, 176 |

**Over 100 ms**: `M6Client.coins` 3 for 8, 154 today and 176 now; `M6Client.parity` 5 for 9, 123 and 124. Both are explained today, and by the same steps now, so the difference is the spread of the measurement. No request takes 100 ms more than today.

## 6. What is still not explained

**Two guards that are both needed.** With `k ≤ a + 2b` and `k ≤ 2a + b` (`crossed`), 3 isn't a result for 5, but each guard alone allows it. Seven requests. The evidence does show why: one guard fails for small `a`, the other for large. A reader could make a case for each of the two, or add all three rows at once, and the check would take either. Adding two guards needs the multipliers of three rows, for which the short list here isn't proved to be enough.

The table has no evidence at all where an unknown is used twice beside another. That is about its rules and not about this reader.

## 7. Recommendation

`#logic_neg_show (explaining)` should use this. The change is one line and its import (`scripts/m218/adopt.patch`): `M191Explain.Read.orSum` asks `M218Joint.tree`. It was tried: the tests of steps M191, M201, M214 and M218 pass but for the two outputs, in M214 and M218, that show today's reason. It is a small change to a public command, so it is a question for Tim.

**Since then**: Tim chose "Yes, add it". Step M218A did it (`doc/reports/REPORT-M218A.md`), and the patch, `M218Explain` and `#m218_show` are gone.

## 8. To repeat it

`lake build Cleap.Tests.M218Tests` computes the explanations again. For the count, at commit a06bf4249, which still has the private command: `lake build` in `scripts/m218`, then `python3 scripts/m218/run.py ask DIR` (9 minutes, four processes) and `time DIR` (1 minute). `python3 scripts/m218/run.py tables scripts/m218/runs.jsonl scripts/m218/times.jsonl` judges the recorded answers and prints `summary.txt`.
