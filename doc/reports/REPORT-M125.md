# Report: step M125 (ask for the rows behind "no solution" late, or name them at once)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-976.md`, M125 · base: main 2b7e0f87cb321feb3694bd960ca95f5bdf1de0ea, Lean 4.36.0 · theory: `Cleap/Bridge/M125Lazy.lean` · tests: `Cleap/Tests/M125Tests.lean` · measurement: `scripts/m125` · trace: `doc/trace/M125.md`

**Name the rows at once, keep only the names, and drop the outcome.** Waiting saves no time when guards are edited, and it keeps 6 to 20 times as much memory.

- **Asking late doesn't pay.** Over 4,962 streams with 16 edits it takes the same time as naming at once, 1.00 to 1.01 in all six sets. The limit fixed before was 0.95.
- **The reason:** 85% of the names are wanted after all. To see that an edit is harmless one has to know which rows are named.
- **Keeping the names is well worth it**: 43 to 69% of the time of a new run after each edit, with or without explanations. It also knows 3.5% more contradictions.
- **Both ways always give the same replies and names.** This is proved for any stream of edits (`through_forced`), so the choice is about time and memory alone.
- Where rows only come or get stronger, no names are ever needed, and asking late saves 2 to 5%.

No rule, table, command or default is changed.

## 1. What is proved

| | |
| --- | --- |
| `Unasked`, `Asked` | what is kept: the outcome of step M53, or the named rows as they were, with their places now. Each has the proof that every row it needs is still served at its place |
| `serves_ok` | a row in the place of another one does if it says at least as much, by step M105's comparison |
| `shows_eq` | a look at the last rows says if step M109 will name rows, without naming any |
| `ask_turn` | an edit that needs no names wouldn't have changed them |
| `turn_forced`, `through_forced` | **after any edits, the late way knows what the eager one knows, with the same names** |
| `State.sound`, `State.excl_term` | "no solution" is true, also on the original term |
| `State.finds` | whatever a new run would find is known |

| Design choice | Instead of | Why |
| --- | --- | --- |
| Three states in the type: nothing found, not asked, asked | names in a thunk, as in step M105 | one sees when names are worked out and when the outcome can go |
| Edits by place, compared with the row at that place | all rows compared with all | one comparison for an edit, and a place is what an explanation gives |
| A changed row is compared with the row of the run | with the row before the edit | a row that gets stronger and then weaker again needs no names (`up_and_down`) |

## 2. The cases of the brief

The system is `a+3 ≤ b`, `2b ≤ 5c`, `3b ≤ 2a+2c`, `c ≤ 4`. The second row isn't needed. All of this is run by the kernel.

| Edit | Late | At once | Test |
| --- | --- | --- | --- |
| a row comes, gets stronger, or is multiplied | stays, nobody asks | stays | `never_asked` |
| **unused edit**: `2b ≤ 5c` changes, and then goes | **asks**, stays | stays | `unused` |
| **removed parent**: `3b ≤ 2a+2c` goes | asks, and there is a solution | the same | `parent_gone` |
| the parent comes back at the end | a new run, with the new place | the same | `parent_gone` |
| a parent goes and a copy is left | a new run | the same | `copy_left` |
| **changed coefficient**, stronger: `3b ≤ a+2c` | stays, nobody asks | stays | `coefficients` |
| changed coefficient, weaker: `3b ≤ 4a+2c` | asks, and there is a solution | the same | `coefficients` |
| changed coefficient of the unused row | asks, stays | stays | `coefficients` |
| two rows more than step M53's limit allows | stays, where a new run finds nothing | the same | `beyond_limit` |

## 3. The measurement

4,962 requests in six sets, one of them held out (`later`). Each has a stream of 16 edits, two of each of eight classes, and one of 8 where rows only come or get stronger.

**Time, for all edits of a set.** Late against at once, and both against a new run each time:

| Set | Late / at once, no explanations | with one after every edit | At once / new run, no explanations | with one after every edit | Rows come or get stronger: late / at once |
| --- | ---: | ---: | ---: | ---: | ---: |
| `fresh` | 1.01 | 1.00 | 0.69 | 0.63 | 0.98 |
| `unit` | 1.00 | 1.00 | 0.59 | 0.53 | 0.97 |
| `sparse` | 1.00 | 1.01 | 0.54 | 0.48 | 0.95 |
| `difference` | 1.00 | 1.00 | 0.51 | 0.43 | 0.95 |
| `mixed` | 1.00 | 1.00 | 0.69 | 0.62 | 0.98 |
| `later` | 1.01 | 1.00 | 0.59 | 0.52 | 0.98 |

A second run had the same counts and ratios within 0.02. The objects that are allocated agree with the times: late against at once is 1.00 in each set.

**Work**, in 84,354 moments with edits of all classes:

| | At once | Late |
| --- | ---: | ---: |
| Runs of step M53 (a new run each time: 84,354) | 55,561 | 55,561 |
| Names worked out | 4,877 | 4,166 |

- **Unused edits:** 17,280 changed or dropped a row that isn't named. All stayed without a run. 2,797 of them made the late way ask.
- **Edits of a named row:** 4,115 of 6,711 stayed as well, since the row said as much as before. For changed coefficients it was 533 of 1,157.
- **Known contradictions:** 33,670, against 32,527 by new runs. The others are beyond the limit of 200 rows or end beside a condition on remainders.

**Memory for each contradiction, before any edit:**

| Set | Late | At once | Numbers in the kept rows, late and at once |
| --- | ---: | ---: | ---: |
| `fresh` | 3.3 KB | 0.6 KB | 80, 13 |
| `unit` | 5.5 KB | 0.5 KB | 138, 14 |
| `sparse` | 7.6 KB | 0.4 KB | 199, 16 |
| `difference` | 6.3 KB | 0.4 KB | 166, 16 |
| `mixed` | 3.4 KB | 0.4 KB | 97, 13 |
| `later` | 5.4 KB | 0.3 KB | 150, 14 |

This is how much the process grows, less a run that keeps nothing. The rows of the request are shared with it, and not counted.

**The rules fixed before:**

| Rule | Outcome |
| --- | --- |
| late instead of at once: at most 0.95 without explanations, 1.02 with one after every edit | **not met** (1.01) |
| late instead of a new run: at most 0.90 in each set, for all three ways to ask | met |
| memory: at most 10 KB for a contradiction | met |

**Losses:** the largest for one stream, late against at once, was 154 µs. That is in one run and close to the noise of a single stream.

## 4. Limits, and the first unmet obligation

- The streams are generated, and the classes of edits are equally frequent because I chose them so. With edits that hardly ever take something away, late is a little better.
- A named row that goes isn't looked for elsewhere, so a copy of it leads to a new run. Both ways do this.
- Step M114's comparison of names and derivations is kept apart, as the brief says. The times here can't be compared with its times, since its streams and its search are others.
- **First unmet obligation:** a proof that step M53 finds the contradiction again on the named rows alone. Step M109 left this open too. It would allow the second run to use fewer rows.

**Commands:** `lake build Cleap.Tests.M125Tests`; `scripts/m125/run.sh DIR` (1 minute after `lake build`). `PROTOCOL.md` was committed before the first run, and `recorded.txt` is that run.
