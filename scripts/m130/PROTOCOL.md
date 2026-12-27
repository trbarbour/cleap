# Step M130: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-1017.md`, M130. Tree: 6e98e1c3 with `Cleap/Bridge/M130Seed.lean`. When this was written `search130` had gone through the small systems, and no request below had been
searched with a seed.

**The question:** step M51's search has a limit of active facts. It starts with the guards, or with the guards and one more fact that follows from them. Which answers does the seed cost or bring,
and is it the slot that it takes, or something else?

## The requests

| Set | What | Size |
| --- | --- | ---: |
| `near`, `near2` | step M41's and M51's neighbours of hard exclusions, all of them | 114, 54 |
| `coupled`, `small`, `crowded` | step M34's and M51's sets, the first ones of each | 1,000, 1,000, 200 |
| `later` | drawn for this step (seed 130) and held out: 2 to 4 unknowns, 3 to 6 guards, coefficients up to 9, constants up to 40 | 1,000 |

Each goes through step M51's rounds, without step M30's finder before them, always with 8 rounds and 2,000 simplex steps. The limits of active facts are **the guards and 4 more, 15, and 60**. Each
is tried with both ways to retire (step M51's advice) and with dominance alone.

## The seeds

| Seed | What |
| --- | --- |
| `cut` | one guard divided with rounding |
| `sum` | the sum of two guards, divided by the common divisor |
| `own` | a fact that is active at the end of the fresh search, with its evidence, if one was derived |
| `idle` | a guard added to the sign of an unknown. It says less than the guard |

Among the possible ones, without the duplicates and for `cut` and `sum` without those that a guard implies, it is the one with the number of the request, modulo how many there are.

## The four runs

| Run | Seed | Limit | Slots left at the start |
| --- | --- | --- | --- |
| `fresh` | no | L | s |
| `seeded` | yes | L | s - 1 |
| `wider` | yes | L + 1 | s |
| `narrower` | no | L - 1 | s - 1 |

`fresh` against `seeded` is the question. **A lost answer is put down to the slot** if `narrower` loses it as well and `wider` has it, **to the seed** if `narrower` has it and `wider` loses it,
**to either** if both lose it, and to **both together** if neither does. The same for a gained one, turned round.

## The measures

1. **Replay.** Step M23's check accepts the archive at the end of every run, and every derivation. `seeds.py` works out every derivation and every solution again without Lean. Any failure ends the
   run. Two runs with opposite answers can't be: `compare` has no such case.
2. **Answers:** the same, with other evidence, lost, gained, for each set, seed, limit and way to retire. **Changed evidence is never counted as a loss.** The reason of a stop is shown.
3. **What a loss is put down to**, as above.
4. **Cost** in simplex steps and facts, which are the same on every machine. No times.

**The rules**, for each seed and limit with both ways to retire:

- **Harmless:** at most 0.5% of the answers of `fresh` are lost, in each set with 100 answers or more.
- **Worth it:** it brings at least 1% more answers than it loses, in all sets together, and no set with 100 requests or more loses more than it gains.
- **A second try is advised** (the fresh search after a seeded one that stops) if it brings back at least 1% of the answers for any seed that is worth it.
