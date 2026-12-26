# Step M92: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-811.md`, M92. Base: main 266c1de6, which has the steps M76 (PR 831), M77 (PR 840) and M83 (PR 865), with `Cleap/Bridge/M92Joint.lean` and `M92Stages.lean`. When this was written, neither the
program nor the new finder had run on any request, and nothing had been timed.

**The questions:** what do limits for all stages together cost, in answers and in time? Is 128 bits for the sums of the rounds with 256 for the last sum better than one common limit? Step M83 chose that pair after it had
seen its results, so it is tried on **new requests only**. Which stage refuses first, and how close do the stages without a check of their own get to their bounds?

## The ways

All have dominance, 60 active facts, 500 divisors for each half, step M63's sound early stop, 8 rounds, 2,000 simplex steps and 1,000 lines of archive, as in step M83. A way is `TABLE/ROUNDS+FINAL`, in bits: for the
tables, for the sums of the rounds, and for the last sum.

| Way | What |
| --- | --- |
| `any/any+any` | step M83's finder without limits: the reference |
| `any/128+256` | step M83's finder with the pair, and nothing for the tables |
| `256/128+256` | **the pair with tables**: this step's finder |
| `128/128+128`, `256/256+256`, `64/64+64` | this step's finder with one common limit |
| `128/128+256` | this step's finder, to see what the limit of the tables alone does |

The first five but `64/64+64` are timed.

## The requests, all new

| Set | What | Size |
| --- | --- | ---: |
| `plain` | small numbers: 3 to 5 unknowns, 4 to 7 guards, coefficients up to 9, constants up to 40 (seed 9201) | 3,000 |
| `equal` | small numbers with an equation: 3 or 4 unknowns, 3 or 4 guards more (seed 9202) | 1,000 |
| `long3` | the law of step M83's `long2`: 2 to 4 unknowns, 3 to 6 guards, coefficients up to 40 bits, constants up to 45 (seed 9203) | 1,000 |
| `longer` | the same with 2 to 5 unknowns, coefficients up to 64 bits and constants up to 70 (seed 9204) | 1,000 |
| `stretched3` | systems with an equation as in `equal`, each guard times a number of up to 60 bits (seed 9205) | 500 |
| `joined3` | the law of step M83's `joined`: guards of up to 48 bits, and one that contradicts their sum with multipliers of up to 32 (seed 9206). None has a solution | 500 |
| `joined4` | the same with up to 64 bits and multipliers of up to 48 (seed 9207) | 500 |
| `huge` | as `plain`, but the constant of one guard has 100 to 400 bits (seed 9208) | 300 |

`plain` and `equal` are the ordinary sets, the other six the long ones.

## The measures

1. **Replies.** Every derivation and every point is checked again without Lean. No two ways may contradict each other. A run without a refused table must be step M83's with the same limits for the sums in every field but the
   time (`find_sums`). More room for the last sum alone may lose no answer (`final_more`).
2. **Answers lost** against `any/any+any`, for each set, by the first refusal of the half that ended the search.
3. **All first refusals**, for each half: a starting table, the row for a sum of unknowns, a step, a sum of the rounds by its kind, the last sum, the replay. **A starting table refused in the first round and one refused
   after a restart are counted apart.**
4. **The gaps:** by a second run with notes, the most bits at each stage against its bound. For the points and the replay, which have no check that can refuse a point or ought not to refuse, also whether they come near
   it. How many cuts used their extra bit.
5. **Time:** for the long sets the clock, five runs with the order turned by one place each time, the median for each request. For the ordinary sets machine instructions of whole processes, because step M83 found the
   clock too uneven there: the same work took 6% more or less.

## The rules

- **The pair is better than a common 128** if `256/128+256` brings back at least half of the answers that `128/128+128` loses on the six long sets together, for at most 5% more time there.
- **The pair is better than a common 256** if it loses at most 1% more of the answers of `any/any+any` there than `256/256+256` does. Otherwise the common 256 is better, unless it takes more than 5% more time there.
- **The tables' checks are worth having** if `256/128+256` loses at most 1% more of those answers than `any/128+256`, and takes at most 5% more instructions on the ordinary sets.
