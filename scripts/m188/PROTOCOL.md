# Step M188: how an input has to change for one requested number, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1440.md`, M188. Tree: main 9af8c368. The limits are the command's (`commandLimits`).

**The question.** `#logic_neg_find` says whether one requested number is a result (step M179A), and how an input has to change so that there is any result (step M180A). Step M188 puts them together: how does the input have to change so that this number is a result? Are the answers right, are they exact only where every alternative rules out something nearer, and what do they cost?

**Known before this was written.** 17 requests were asked once to see the texts: `boxes` 8 for 2 and 5, and 12 for 3 and 2, `turned` 8 for 2, `rest` 4 and 1 for 0, `nearer` 6 for 1 and 3, `total` (3, 2) for 7 and (6, 2) for 3 and 5, `eight` 14 for 13 and 16, `nine` 14 for 3, `late` 6 for 2, `pairUp` (9, 2) for 10. None of the generated queries was.

## The requests

One value, and where it is excluded, every public input in both directions.

- **boxes, turned** (sizes 0 to 22, numbers 0 to 5) and **rest** (stock 0 to 11, numbers 0 to 7): every size with every number. So the plain replies alone are the whole re-entry, and a program can check each change against them without knowing the query. `turned` is `boxes` with its alternatives reversed.
- **total** (no choice), **ride**, **odd**, **pairUp** (four alternatives), **eight** (eight alternatives), **stops** (step M180's four queries with a search that stops, and `nearer`, where it stops for one number only), and step M171's desk **shared** (no choice, names used several times).
- **random** and **steps**: step M180's 40 and 12 generated queries, at its points.
- Except in the first three and `nearer`, up to four numbers for each point, by a fixed seed: two that are results at another number of an input but not today, one that is a result today, and one that no near point has.

## How the answers are judged

`run.py tables` has every result of every alternative by trying all values of the unknowns, without Lean, for every number of the input from 0 to 120. Step M180's judge is used as it is, with "has the requested number" for "has a result".

- **exactly n, by alternative w**: n is the nearest number with which the value is a result, and w is the first alternative that has it there. If another alternative is right, but not the first, it is counted.
- **n is enough, by alternative w**: w has the value at n, and the bound, if any, isn't beyond the nearest number. At least one alternative is named as open.
- **at least n**, **never**: as in step M180.
- **Asked again** (`run.py again`): the public command is asked for the same number at each new input. It has to say "has a result" there, and "this value is excluded" at the number just before it.
- No change for one number is nearer than the nearest for any result.
- **One wrong answer is a failure of the step.** Everything that isn't `exactly` or `never` is a miss, and each is named. Misses are expected in `stops` only.
- A control: wrong answers made from the right ones, as in step M180. How many are noticed is counted.

**Changes for any result** are asked and searched by code that this step doesn't touch. `scripts/m180a/check.py` is run once more all the same.

## Cost

`run.py time`, one process alone, five rounds in turn, medians: every sixth request of the queries that aren't generated and have the value excluded. Nothing is slower unless it is asked for. Every input over 100 ms is named.

One JSON line for each request is kept in `runs.jsonl`, `again.jsonl` and `times.jsonl`.
