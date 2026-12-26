# Report: step M90 (both ends of a box in one pass)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-811.md`, M90 (PR 867) · base: main 01be3ec8, Lean 4.36.0 · code: `Cleap/Bridge/M90Ends.lean` · tests: `M90Tests.lean` · measurement: `scripts/m90` · trace: `doc/trace/M90.md`

**It isn't worth adopting. One pass reads half as many rows and gives the same search, but steps M49 and M62 get only 1.6% and 1.2% faster.** The boxes alone get 9.5% faster. The threshold was 5% for both programs.

- **Proved for all systems, sides and budgets:** the same two ends (`fold_same`), the same reply with the same work left (`boxWith_same`, `boxesWith_same`), and the same runs of both programs (`turnsWith_same`, `chooseWith_same`).
- **Stopping the pass early is slower than not stopping.** It reads 26% fewer rows again, and its test at every row costs more than that.
- **Why there is so little to gain:** the old code already works out the expensive part of a row in one of its two passes only.

No rule, table, command or default is changed, and steps M21, M40, M49 and M62 aren't either.

## 1. Two passes and one

For each unknown the search asks where its numbers start (`start`, the largest lower bound) and where they stop (`stop`, the smallest upper bound). Each is a pass over the rows.

| Way | What it does | Demand |
| --- | --- | --- |
| `library` | the two passes of step M21 | every row twice. What the other unknowns can contribute (`low`) is worked out once for each row: for a negative coefficient in `start`, otherwise in `stop` |
| `once` | one pass (`fold`) | every row once, and `low` as before |
| `early` | one pass that stops where no number is left (`cut`) | the rows up to that one |

**What changes with `early`:** the rows after the stop aren't read, and the two ends can be others than step M21's (`M90Tests.empty`: 3 and 2 instead of 5 and 2). The numbers between them are the same (`cut_same`), and that is all that the search uses. In the other two ways nothing is cut short.

| Design choice | Instead of | Why |
| --- | --- | --- |
| `Ends` is a function with its proof | a copy of the search for each way | the search is written once, and a wrong pass can't be used (`hasty_refused`) |
| `Alike` asks for the same numbers | for the same ends | the weaker demand is what `early` meets, and it is enough for `boxWith_same` |
| The order, the cleared boxes and the sides are step M21's | a new schedule | the brief keeps them |

**The cases of the brief** (`M90Tests`): `empty`, `singleton`, `mixed` for both signs, `none_` and `zero` for no unknowns, `first_box` for the first box with a solution, and `credit` for equal work with nothing left.

## 2. The measurement

`scripts/m90/PROTOCOL.md` was fixed before the first run. The 3,412 requests are those that step M30's finder leaves open, from five sets.

| Boxes alone, at most 2,000 numbers | `library` | `once` | `early` |
| --- | ---: | ---: | ---: |
| Rows read for the ends | 25,740,222 | 12,870,111 | 9,515,521 |
| Small objects | 27,767,863 | 29,977,512 | 29,977,512 |
| Time | 985 ms | 891 ms | 933 ms |

| Programs at equal credit | `library` | `once` | `early` |
| --- | ---: | ---: | ---: |
| `turns` (step M49), small objects | 39,946,663 | 40,290,731 | 40,290,731 |
| `turns`, time | 1,550 ms | 1,525 ms (**-1.6%**) | 1,531 ms (-1.2%) |
| `choose` (step M62), small objects | 40,136,099 | 40,560,113 | 40,560,113 |
| `choose`, time | 1,539 ms | 1,520 ms (**-1.2%**) | 1,528 ms (-0.7%) |

- **More objects, not fewer:** exactly one more for each of the 2,209,649 times that ends are asked for. That is the pair with both of them.
- **Losses:** with `once`, 378 requests were slower in `turns` and 641 in `choose`, by 2.4 ms at most and by 30 ms together. The programs do less work there, so I take it for noise. The gain is of the same size as that noise.
- **Rule of the protocol:** at least 5% less time in both programs. Not met.

**Where the time goes instead.** In 1,911,708 of the 2,209,649 cases, 87%, no number is left. The search has then already made all rows with the previous number put in, and they are thrown away.

## 3. What this suggests

- **P1. Leave the two passes.** They are simpler, and their proofs exist.
- **P2. If the boxes ever need to be faster, ask for the ends before the rows are made.** The numbers above say that nearly nine in ten of these lists are made in vain. I haven't tried it.

The systems are generated, and only requests that step M30 leaves open were timed.

## 4. Checks, trusted inputs, and what is open

**Commands:** `scripts/m90/run.sh DIR` (about three minutes, after `lake build`). `scripts/m90/recorded.txt` is the output behind this report.

| What | By |
| --- | --- |
| Equal replies and equal work | the theorems, and `check.py` on the compiled programs, for each request |
| Rows read | a twin of the search that counts (`counted_ends`: the counter changes nothing), and `check.py`, which runs the boxes again with its own code |
| Objects | Lean's counter of small objects. Large numbers aren't in it |

**Timing:** one container with 4 cores, compiled Lean, five runs in one process, every second one with the ways in reverse order, the median for each request. Nothing else ran.
