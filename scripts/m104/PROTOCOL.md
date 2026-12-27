# Step M104: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-867.md`, M104. Base: main 72e626e4, which has the steps M85 (PR 890) and M92 (PR 917), with `Cleap/Bridge/M104Work.lean`. When this was written, nothing of this step had been timed.

**The question:** how well can the time of the finder be predicted from what is known before each simplex step? Do the lengths of the numbers help, beside the number of steps and of table entries? What does the predictor cost?

## The finder

Step M92's, with step M83's limits for the work: 60 active facts, 500 divisors for each half, 8 rounds, 2,000 simplex steps, 1,000 lines of archive. One common limit for all numbers: 64, 256 or 4,096 bits. Its notes see the table
before each step, and don't change the reply. `evaluate.py` compares every reply with the one of the finder without notes.

## The predictors

Each is a constant for the run and the named features, with a rate of at least 0 for each.

| Name | Features |
| --- | --- |
| `S` | steps |
| `E` | entries of the steps' tables |
| `SE` | both |
| `G` | both; for steps with a number of 32 bits or more also the entries, and the entries times the square of the length in words. **The length is that of the denominator and of the step's own entry** (`glance`) |
| `W` | as `G`, with the longest number of the whole table (`scan`) |

`SE` is there to tell the gain by lengths from the gain by a second feature.

**The fit** makes the sum of the squares of the relative errors, (predicted - measured) / measured, as small as possible over the training runs. The rates are fitted once and then used on all fresh runs as they are.

## The requests, all new

| Set | Law | Training | Fresh |
| --- | --- | --- | --- |
| `plain` | 3 to 5 unknowns, 4 to 7 guards, coefficients up to 9, constants up to 40 | 1,500 (seed 10401), 256 bits | 1,500 (10411), 256 bits |
| `equal` | with an equation, 3 or 4 unknowns | 500 (10402), 256 bits | 500 (10412), 256 bits |
| `long` | 2 to 4 unknowns, 3 to 6 guards, coefficients up to 40 bits | 500 (10403), 256 and 4,096 bits | 500 (10413), 256 bits |
| `joined` | guards of 48 bits, and one that contradicts their sum | 300 (10404), 4,096 bits | |
| `broad` | as `plain`, 5 or 6 unknowns and 8 to 10 guards: long rounds | | 300 (10415), 256 bits |
| `longer` | 2 to 5 unknowns, coefficients up to 64 bits | | 500 (10416), 64 bits (early refusals), 256 and 4,096 bits |
| `joined5` | as `joined`, with 64 bits: replays with long numbers | | 300 (10417), 4,096 bits |
| `huge` | as `plain`, with one constant of 100 to 400 bits | | 300 (10418), 4,096 bits |

The last four laws aren't in the training. Small: `plain`, `equal`, `broad`. Long: the other fresh runs.

## The measures

1. **Whole requests.** The clock, five runs, the median for each request. A request without a step counts as well. The error factor is the larger one of predicted / measured and measured / predicted. For each predictor the median, the 90th
   and the 99th percentile, on the small and the long runs, and also on **long rounds** (15 steps or more for each round that began), **early refusals** (a table over the limit and no answer) and **replays** (a derivation).
2. **Single steps.** Each step of the first 60 requests of each run is repeated alone, at most 40 steps of a request: the least of five batches of 20. The predictors `S`, `E`, `G` and `W` are fitted anew on the training steps, without a constant for
   a run, and judged in the same way.
3. **The charge.** Machine instructions of whole processes (cachegrind) with the notes of `S`, `E`, `G` and `W` against no notes, on the fresh `plain` and on `longer` with 256 bits.
4. **The guaranteed bound.** For the steps of measure 2, the counted work (`stepWork`) against `most`, for the table's shape and the run's limit.

## The rules

- **Lengths are worth it** if the 90th percentile of `G` or `W` on the long runs is at most 0.8 times the one of `E` and of `S`, and on the small runs at most 1.05 times.
- **The short look is enough** if the 90th percentile of `G` is at most 1.1 times that of `W`, on the long runs.
- **A predictor is cheap** if it takes at most 1% more instructions on both sets.
