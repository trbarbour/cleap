# Step M75: what is measured, fixed before the first full run

Brief: `doc/TASK-LEAN-AFTER-754.md`, M75. Tree: ebae4568 with `Cleap/Bridge/M75Once.lean`. Only the 54 requests of `near2` had been run, to try the counter.

**The questions:** how often does each compiled finder run its first half, is anything but the time different, and what does the second run cost?

## The ways

All with step M51's recommended limits: 8 rounds, 2,000 simplex steps, 60 active facts, 1,000 lines, dominance, no eviction.

| Way | What |
| --- | --- |
| `original` | step M51's finder |
| `once` | `M75Once.find` |
| `named` | step M51's text with a name for the first half, and the same projections of it. A control: many projections of one value |
| `first` | the first half alone, which is step M30's finder |
| `m41` | step M41's finder with the same limits, which step M51 was compared with |

## The requests

| Set | What |
| --- | --- |
| `old` | all 161,261 requests of step M51 |
| `held` | 3,000 new systems with 4 to 7 unknowns, 5 to 9 guards, coefficients up to 9 and constants up to 40 (seed 75) |

`held` also runs with small limits, for the stops: 1 round; 30 simplex steps; 10 facts; 10 lines.

## The measures

1. **Runs of the first half, twice independently.** `emitted.py` reads the C code that Lean emits and goes through every path. `m75count` counts the calls in the linked program, on every request: the linker sends them through `count.c`. This program isn't used for times.
2. **Results.** `original`, `once` and `named` must agree in every field of the result: the reply with its evidence, rounds, steps, facts, and a hash of the whole state at the end. `find_same` proves this, so a difference would be an error of the measurement or of the compiler.
3. **Time**, five runs of each way in one process each, the order reversed in every second run. The median for each request. Requests that the first half answers, those that the second one answers, and the stops apart. The distribution of the difference, the slowest requests, and the requests that got slower.
4. The saving should be the time of `first`. That is checked by the sums.

**The rule:** the repair is recommended if the results are the same, the count is 1 on every path, and the total time isn't longer on either set.

## Changes after this was fixed

None.
