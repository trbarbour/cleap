# Step M180: the nearest change over all alternatives, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1379.md`, M180. Tree: main 792233c3. The limits are the command's (`commandLimits`).

**The question.** `#logic_neg_find (changing := x)` says how a named input has to change, but not for a query with choices. Step M180 opens the input in each alternative and takes the smallest distance. Are the answers right, are they called exact only where every alternative rules out something nearer, and what does each alternative cost?

**Known before this was written.** 15 requests of `Cleap/Bridge/M180Client.lean` were asked once to see the texts: `ride` (9, 2), `boxes` 8, 13 and 30, `odd` 3, `pairUp` (9, 3), `eight` 17, `nine` 17, `late` 6 and 2, `lateLast` 7, `behind` 6, `alone` 8. None of the generated queries was.

## The requests

Any result, and where there is none, every public input in both directions.

- **ride** (56 points), **boxes** (0 to 31), **odd** (3), **pairUp** (48 points, four alternatives), **eight** (12 to 20, eight alternatives). `boxes` allows 6, 10, 12, 18 and 20 only, so there are gaps, and at 11 and 19 the two alternatives are nearest in different directions.
- **stops**: `late`, `lateLast`, `behind` and `alone`, needs 4 to 11. One alternative has no result, but the search can stop before it shows that.
- **random**: 40 queries, seed 180, with 2 to 4 alternatives. They share one or two guards, and each has two or three of its own and its own result. 2 or 3 unknowns up to 3, with a name for a sum. Two points without a result and one with.
- **steps**: 12 queries whose first input has to be a multiple of something plus a constant, with other numbers in each of 2 or 3 alternatives. Four have two alternatives with the same numbers, so every distance is a tie.
- **M171**: step M171's desk `shared` at 40 points and its `crates` at 22, without choices. The whole reply has to be the command's, letter by letter.

## How the answers are judged

`run.py tables` tries **all** values of the unknowns in each alternative without Lean, for every number of the input from 0 to 120. No guard of the generated queries can change beyond that (`settled` checks it for each). For `stops`, the alternative with the trap never has a result: 9·(a − 3b) would be 1 or 2.

- **exactly n, by alternative w**: n is the nearest number with a result in any alternative, and w is the first alternative that has one there. If another alternative is right, but not the first, it is counted.
- **n is enough, by alternative w**: w has a result at n, and the bound, if any, isn't beyond the nearest number. At least one alternative is named as open.
- **at least n**: the nearest number isn't before n.
- **never**: no alternative has a result in this direction.
- **One wrong answer is a failure of the step.** Everything that isn't `exactly` or `never` is a miss, and each is named. Misses are expected in `stops` only.

## Cost

- For each direction and alternative the searches and their time are recorded. For comparison each alternative is also asked for its own nearest number, as if it were alone: does the shared distance save searches?
- `run.py time`, one process alone: ride, boxes, pairUp, eight, stops, five rounds in turn, medians. The time for one input, against the number of alternatives, and what is left for reading and for the kernel. Nothing is slower unless it is asked for, so there is no threshold. Every input over 1 second is named.

One JSON line for each request is kept in `runs.jsonl` and in `times.jsonl`.

**Changed after the run**: `run.py` first called a plain reply from the table wrong everywhere. In `stops` at 4 and 5 (not `behind`) the trap already stops the plain search at today's number, so the command asks the table and there is no "no" to start from. These six requests are counted as `table`. No question and no other rule was changed.
