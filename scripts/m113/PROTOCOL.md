# Step M113: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-928.md`, M113. Base: main e5802be8, which has the steps M95 (PR 940) and M96 (PR 963). When this was written, the finder had not run on any request of the sets below, and nothing had been counted.

**The questions:** how often does one look at a round's facts replace the checks at its pivots? What does that save, with the same answers? What is lost if there is only the look? What does the weaker contract, only for the tables, give and save?

## The ways

All have step M92's limits for the work (500 divisors for each half, 8 rounds, 2,000 simplex steps, 60 active facts) and for the sums (128 bits in the rounds, 256 for the last one). A way is NAME/BITS, with the limit for the tables.

| Way | What | Contract |
| --- | --- | --- |
| `free` | no check of a table | none: the reference for the cost |
| `each` | step M92's check before each operation | all numbers |
| `mixed` | the look, and `each` where it says no | all numbers, **the same finder as `each`** (`mixed_find`) |
| `alone` | the look, and no round where it says no | all numbers, fewer answers |
| `tables` | a check of each new table, after the step | **weaker:** only tables. Other numbers have up to twice the length and 1 |
| `half` | the look for tables, and `tables` where it says no | the same as `tables` (`half_find`) |

The limits are 64, 256 and 1,024 bits. `each` also runs with 129 and 513 bits, because `tables/64` and `tables/256` can make numbers of that length. That is the fair comparison of the two contracts.

## The requests, all new

| Set | What | Size |
| --- | --- | ---: |
| `plain` | step M92's law: 3 to 5 unknowns, 4 to 7 guards, coefficients up to 9, constants up to 40 (seed 11311) | 2,000 |
| `equal` | small numbers with an equation (seed 11312) | 1,000 |
| `medium` | 2 to 4 unknowns, 3 to 6 guards, coefficients up to 16 bits, constants up to 20 (seed 11313) | 1,000 |
| `long` | the same with up to 40 and 45 bits (seed 11314) | 1,000 |
| `longer` | 2 to 5 unknowns, up to 64 and 70 bits (seed 11315) | 1,000 |
| `stretched` | systems with an equation, each guard times a number of up to 60 bits (seed 11316) | 500 |
| `wide` | 8 to 12 unknowns, 5 to 8 guards with 2 or 3 coefficients other than 0, up to 9 (seed 11317) | 300 |

`plain` and `equal` are the ordinary sets, `medium`, `long`, `longer` and `stretched` the long ones. In `wide` the look multiplies with many unknowns, though each row is short.

## The measures

1. **Replies.** Each derivation and point is checked again without Lean. `mixed` must agree with `each` in every field, and `half` with `tables`. No two ways may contradict each other.
2. **The look:** how many rounds and simplex steps it covers, for each set and limit.
3. **Answers** of each way, against `free`.
4. **Cost** in machine instructions of whole processes, from cachegrind, less those of a run that only reads the requests. No clock is used, so the machine needn't be idle. For it, the first 500 requests of each set (300 of `wide`), with 256 bits, all ways; and `each`, `mixed` with 1,024 on the long sets.

## The rules

- **The look is worth having** if on the ordinary sets together `mixed` saves at least half of what `each` costs more than `free`, and if on the long sets together it costs at most 1% more than `each`, all with 256 bits.
- **The weaker contract is worth naming** as a choice if `tables/256` answers at least as much as `each/513` on the long sets for fewer instructions. Otherwise a larger limit of step M92's kind is better.
- **The look alone is good enough** if it loses at most 1% of the answers of `each` at 256 bits on all sets but `wide`.

## One repair before the counts were used

The first version of the look refused every fact that has the name of an unknown. I had thought that the finder makes none, but a bound or a cut can give back `0 ≤ y` under that name. So the look failed after most restarts, at
any limit: on `plain` it covered 69% of the simplex steps with 256 bits and with 1,024. The first run (seeds 11301 to 11307) showed this. Now the look accepts such a fact if it says `0 ≤ y`. All sets got new seeds after the
repair. The ways, sizes, measures and rules are unchanged.
