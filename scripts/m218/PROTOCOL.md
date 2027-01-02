# Step M218: a guard about a whole sum, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1635.md`, M218 (PR 1702). Base: main b89a8f2a.

**The gap.** Of the 352 sums with evidence in step M214's record, 23 have only a reason: `M6Client.coins` (`2a + 3b = k`) 7, `M7Client.together` (`k ≤ a + b`) 16. All have `fibreCover` evidence that names one guard.

`#m218_show` adds the named guard to one side of the value's equation, where `#logic_neg_show (explaining)` has only a reason.

**Known before this was written.** The requests in `Cleap/Tests/M218Tests.lean` were asked, and the 23 were found in step M214's record. None of the drawn queries was asked.

## Requests

- **Step M214's 2,847**, among them the 23.
- **New, 612**: `M218Client`'s `swapped`, `strict`, `scaled`, `uneven`, `crossed`, with inputs 0 to 8 and the numbers 0 to 11; and `local_`, a choice, with six inputs.
- **Held out, 840**: ten queries drawn by a fixed seed (`queries.py`), six with one guard and four with two, with inputs 0 to 6 and the numbers 0 to 11. A guard has coefficients of 1 to 4 and is a lower or an upper bound.

## Expected

1. All 23 are explained, and `together` and `coins` by one leaf each.
2. In the drawn queries with one guard no request with evidence is left without an explanation, unless the guard and one side of the value don't clash in numbers that aren't whole. Such requests are counted.
3. In those with two guards some are left.

## Rules

- **Stop** and tell Tim if an explanation contradicts a result, or if a request that is explained today, or has no evidence, gets other words.
- **The judge** is step M184's, for the choice step M191's. Guards and results are written without Lean. All results are looked for, with all guards and with the named ones alone.
- **The evidence missing, or there twice**: nothing new may be said.
- Where more is true than is said, it is counted.
- The control: wrong explanations made from right ones, and how many the judge notices.

## Time

One process alone, five rounds in turn, medians: the 23, and as many requests explained today. Each explanation over 100 ms is named, and each that is more than 100 ms slower than today's.

## Changed after the run

The judge reads guards with `<=` and `==` only, and stopped at the query `strict`. Its guard is now written there as `k + 1 <= a + b` in place of `k < a + b`, which is the same for whole numbers. No request was asked again.

For the 17 explained requests with a choice, the first run's record said that damaged evidence is refused although that wasn't tried (found in review). `Joint.lean` tries it now. The 72 requests of that query were asked again: every line is as it was recorded, and damaged evidence is refused for all 17.

Step M218A removed `M218Explain`, which `Joint.lean` imports. To ask the requests again as here, take commit a06bf4249. `scripts/m218a/check.py` asks the public command.
