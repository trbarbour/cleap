# Step M93: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-811.md`, M93. Base: main 9c48a28c, which has step M83 (PR 865), with `Cleap/Bridge/M93Store.lean` and `M93Reuse.lean`. When this was written, the new finder had not run on any request, and
nothing had been timed. Only step M83's finder had run, on step M83's requests, to explain its six exceptions (`repeats`).

**The questions:** what does a client save if the second half of the search takes over the sums of the first, refused or made? And if a second half that would only repeat the first round isn't run?

## The ways

All have step M83's allowances: 60 active facts, 500 divisors for each half, 8 rounds, 2,000 simplex steps, 1,000 lines of archive. The limits are 64 bits for the rounds, and 64 or 128 for the last sum.

| Way | What |
| --- | --- |
| `m83` | the original search |
| `plain` | this step's finder with a store that keeps nothing: what the new code costs by itself |
| `refusals` | carries refused sums to the second half, which runs as before |
| `sums` | carries all sums, and uses them within a half, too |
| `plain+leave` | without a second half that would repeat the first round |
| `sums+leave` | both |
| `stop` | **a broken control**: no second half after any refused last sum |

## The requests, all new

| Set | What | Size |
| --- | --- | ---: |
| `plain` | small numbers: 3 to 5 unknowns, 4 to 7 guards, coefficients up to 9, constants up to 40 (seed 9301) | 3,000 |
| `equal` | small numbers with an equation: 3 or 4 unknowns, 3 or 4 guards more (seed 9302) | 1,000 |
| `middle` | 2 to 5 unknowns, 3 to 6 guards, coefficients up to 25 bits, constants up to 30 (seed 9304) | 1,000 |
| `long4` | the law of step M83's `long2`: 2 to 4 unknowns, coefficients up to 40 bits, constants up to 45 (seed 9303) | 1,000 |
| `stretched4` | systems with an equation as in `equal`, each guard times a number of up to 60 bits (seed 9305) | 500 |
| `joined5` | guards of up to 48 bits, and one that contradicts their sum with multipliers of up to 32 (seed 9306) | 500 |

`plain` and `equal` are the ordinary sets, the other four the long ones.

## The measures

1. **Replies.** Every derivation and every point is checked again without Lean. Each way but `stop` must have the reply and the evidence of `m83` on each request (`find_same`). `stop` may only lose answers.
2. **Work:** how often a second half was left out, how often the store was asked, and how often it knew the bits or the sum.
3. **Time:** the clock on all sets, five runs with the order turned by one place each time, the median for each request. Machine instructions of whole processes on all sets as well, because the clock is uneven. For long numbers
   the clock decides, and for ordinary ones the instructions (step M83, section 5).
4. **Repeated last sums:** for each request whose first half ends at a refused last sum, the round in each half and whether it was the same sum.

## The rules

All replies are the same, so the times can be compared over all requests. A way saves enough if, against `m83`,

- on the long sets together it takes at least 5% less time by the clock, for both limits of the last sum, **and**
- on the ordinary sets together it takes at most 1% more instructions.

`stop` is refused if it loses one answer.
