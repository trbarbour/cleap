# Step M83: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-754.md`, M83. Base: main 4099822e, which has steps M63 (PR 797) and M66 (PR 774), with `Cleap/Bridge/M83Sums.lean`. When this was written, the program had run on the
first 200 requests of `tens` only, to see that it works, with limits of 16 bits, 16 and 32, and none. It had run on no request of the new sets, and nothing had been timed.

**The questions:** what does a limit of its own for the last sum bring back, against a common one? What do the checks cost, now that a cut is looked at by its fact alone? How much work is done twice?

## The ways

All have dominance, 60 active facts, 500 divisors **for each half**, step M63's sound early stop, 8 rounds, 2,000 simplex steps and 1,000 lines of archive. A way is `BITS+FINAL`: the limit for the sums of
the rounds, and the one for the last sum. The check of the finished derivation has the larger of the two.

| Way | What |
| --- | --- |
| `m63` | step M63's finder as it is in main |
| `any+any` | the search of this step without limits. It must be `m63` in every field but the time (`find_same`) |
| `64+64`, `128+128`, `32+32` | one common limit |
| `64+128`, `32+64`, `32+128` | a separate limit for the last sum |
| `64+256`, `64+any` | the same, to see what is lost in the rounds |

`m63`, `any+any`, `64+64`, `64+128` and `128+128` are timed: three runs, the second in the reverse order, and the median for each request. The others run once, and their times aren't used.

## The requests

| Set | What | Size |
| --- | --- | ---: |
| `open` | step M63's: the requests of step M51 that its second half runs on | 14,666 |
| `m33`, `m45`, `parts`, `thousands`, `scaled`, `tens` | step M63's others | 27,256 |
| `long`, `stretched` | step M66's, with long numbers | 1,000 |
| `long2` | **held out**: as `long`, with 2 to 4 unknowns, 3 to 6 guards, coefficients of up to 40 bits and constants of up to 45 (seed 8301) | 1,000 |
| `stretched2` | **held out**: the 500 systems of step M33's `equalities` after those of `stretched`, each guard times a number of up to 60 bits (seed 8302) | 500 |
| `joined` | **held out**: 2 to 4 guards with coefficients of up to 48 bits, and one more that contradicts their sum with multipliers of up to 32 bits (seed 8303). None has a solution | 500 |

## The measures

1. Replies. Every derivation and every point is checked again without Lean. No two ways may contradict each other. A way without a refused sum must be `any+any` on that request.
2. Answers lost and gained against `any+any`, for each set, and why there is no answer: the search's own reason, the last sum, or the replay.
3. Time: the sum, the median, 99% and the most of a set, and requests that became slower or faster by more than 10% and 100 microseconds.
4. By a second program run with a note of each sum: how many sums the rounds make, of each kind, how many of the second half's the first one had made from the same rows, how many the check makes again, the most bits
   in the rounds, and the bits of the last sum.

## The rules

- **A separate limit pays** if `64+128` brings back at least half of the answers that `64+64` loses on the three held-out sets together, for at most 5% more time over all sets.
- **It is better than a larger common limit** if `64+128` loses at most 1% more of the answers of `any+any` on the held-out sets than `128+128` does. Otherwise `128+128` is better, unless it takes more than 5% more time.
- **The shortcut for cuts pays** if `64+64` takes at most 5% more time than `any+any` over all sets. Step M66's estimate for every sum took 14 to 20% more.

## After the first run

The first run left the second rule at its edge: `64+128` loses 2.6% more answers than `128+128`, and `128+128` took 5.1% more time, which is just over the limit of the rule. **Half of that difference came from `open`, where
the two do exactly the same work**, so it is noise. So there is a second look (`again.sh`), and its results stand apart in the report:

- the same four ways, seven runs each with the order turned by one place each time, on all sets but `open`, and the median for each request;
- one more way, `128+256`, once on the same sets. **This way was chosen after the results were known.**

The second look didn't settle it: seven runs of the same way took between 20 and 28 seconds. So a third one counts machine instructions of whole processes (`count.sh`), which don't depend on what else the machine does:
every 10th request of the seven sets with small numbers, and every 3rd of the five with long ones.

The rules haven't changed.
