# Report: step M89 (an elimination that ends at a row that can't hold)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-811.md`, M89 (PR 867) · base: main 01be3ec8, Lean 4.36.0 · code: `Cleap/Bridge/M89Stop.lean` · tests: `M89Tests.lean` · measurement: `scripts/m89` · trace: `doc/trace/M89.md`

**With a third reply, "the original rows have no solution", step M52's driver settles 27,489 of the 72,919 orders that it refuses today. The runs without that reply take up to 4% longer, and all runs together 11 to 43% less time on the made sets.** Look before the cleaning, not after it: the replies are the same, and it is faster.

- **Two thirds of these orders need no elimination.** In 18,165 of them the row is there at the start, so one look at the original rows would do. 9,324 need one link or more.
- **Step M53's driver doesn't need this.** Its outcome keeps the last rows, and one look at them finds the same orders. The new driver only gets there sooner.
- **Proved:** the reply is right for the original rows, everything else is step M52's or M53's reply unchanged, and both times of looking agree.
- Of the 45 systems of step M25 one is settled, in one of its two orders (`A:10830`).

No rule, table, command or default is changed, and steps M52 and M53 aren't either.

## 1. The third reply

| Design choice | Instead of | Why |
| --- | --- | --- |
| A row counts if no coefficient is negative and its constant is positive (`never`) | a search for a contradiction among several rows | it is exact for one row (`never_iff`) and one pass. Step M70's probe is for several rows |
| The reply has the links and the row as evidence (`Dead`) | a yes or no | the exclusion of the original rows is a theorem about the evidence, without the driver |
| `Reply` has `complete`, `impossible` and `stopped` | a new kind of stop | a stop says nothing about solutions, and must not be mistaken for this |
| The rows are looked at before each link and at the end | only the new rows | the pass is short beside the cleaning, which compares pairs |
| The limit on rows is asked before the rows are made, as before | looking first | otherwise the limit wouldn't protect |

| Theorem | Says |
| --- | --- |
| `Dead.excl`, `Dead.excl_term` | the original rows have no solution, and the original term has no result |
| `Dead.derivation` | step M23 has a derivation for the original rows, by step M70's way back. So this finds nothing that a complete search before the first link would miss |
| `run_same` | without the third reply it is step M52's reply: the same chain or the same stop |
| `run_solution` | rows with a solution never get it |
| `run_when` | before or after the cleaning: the same reply after the same number of links, for every cleaner that keeps such rows |
| `around_keeps`, `normal_keeps`, `ofRule_keeps` | all cleaners of steps M42 and M52 do, with any rule |
| `run_clear` | a completion leaves no such row |
| `Mixed.…` | the same for step M53, also where a condition on remainders is left beside the row |

**The cases of the brief** (`M89Tests`): the row before any link, where step M52 stops at its limit (`at_once`); after two links, where it stops at a coefficient (`after_two`); a neighbour with a solution (`neighbour`); a negative coefficient with the same constant (`escapes`). With another order the same rows are refused as before (`other_order`), so a stop still says nothing.

## 2. What it settles

All unknowns but the first are taken out, in every order. The limit is 200 rows, and step M52 cleans with `around`.

| Set | Orders | Refused before | Now no solution | Of these after a link | Requests settled for the first time |
| --- | ---: | ---: | ---: | ---: | ---: |
| step M25's systems | 262 | 223 | 1 | 1 | 1 |
| fresh | 20,854 | 19,899 | 3,527 | 192 | 462 |
| unit | 21,544 | 8,675 | 3,886 | 2,005 | 88 |
| sparse | 103,728 | 23,747 | 12,308 | 4,514 | 38 |
| difference | 50,994 | 0 | 0 | 0 | 0 |
| new | 59,080 | 20,375 | 7,767 | 2,612 | 279 |
| **step M52 together** | 256,462 | 72,919 | **27,489** | 9,324 | 868 |

"For the first time" means that no order was complete before.

- **Another 100,843 orders were complete, and their last rows have such a row.** There the answer was known to whoever looked. The new reply saves 356,741 links in them.
- **Step M53:** 4,370 of its 12,848 orders with another end than completion get the reply, and so do 1,817 complete ones. One look at the last rows finds each of them, since such a row stays until the end.

## 3. What it costs

Time for all orders of a set, against the driver as it is:

| Set | All requests: looking before the cleaning | after it | Requests without the reply: before | after |
| --- | ---: | ---: | ---: | ---: |
| step M25's systems | -1% | +4% | -1% | +4% |
| fresh | -17% | -4% | -1% | +0% |
| unit | -33% | -17% | +3% | +4% |
| sparse | -41% | -26% | +4% | +5% |
| difference | -11% | -5% | +4% | +4% |
| new | -43% | -27% | +3% | +5% |
| step M53, step M25's systems | +7% | | +8% | |
| step M53, fresh | -26% | | +6% | |
| step M53, wide | -22% | | +3% | |
| step M53, new | -29% | | +3% | |

- **Largest loss for one request:** 0.7 ms for all its 120 orders together. Runs without the reply were slower in 2,165 of 4,377 requests of step M52.
- **Rule of the protocol:** more orders settled than by one look at the end, and less than 5% on the requests without the reply. **Step M52 meets it with looking before the cleaning.** Step M53 doesn't: no order is gained, and two sets are above 5%.

**A trap that cost a run.** My first driver was 1.8 times as slow where nothing is found. The rows are fields of a link in the chain, and I had written `R.clean rows` there, so the compiled program cleaned them again to store them. No theorem can see that, because the function is the same. `linked` gives the cleaned rows that are there already.

## 4. What this suggests

- **P1. Where step M52's driver is used, take `M89Stop.run .made`** in its place. Old completions and stops stay as they are.
- **P2. Without that, look at the original rows once.** It is the cheapest part, and settles two thirds.
- **P3. Leave step M53's driver, and look at its last rows.** If many requests without a solution are expected, `Mixed.run` saves about a quarter of the time.
- **P4. This doesn't replace step M70's probe.** That one looks at several rows together, and by `Dead.derivation` a complete search of that kind can find all of this.

The systems are generated. The share of requests without a solution among users' queries isn't known, and the saving depends on it.

## 5. Checks, trusted inputs, and what is open

**Commands:** `scripts/m89/run.sh DIR` (about four minutes, after `lake build`). `scripts/m89/PROTOCOL.md` was fixed before the first run and says what was changed. `scripts/m89/recorded.txt` is the output behind this report.

| What | By |
| --- | --- |
| Each reply of each way, 274,766 orders | `check.py` runs both eliminations again with its own code. The order in which `pointwise` compares rows is taken from step M42 |
| No solution where the reply says so | the theorem, and a search through small numbers |
| Looking before and after the cleaning | `run_when`, and the replies |

**Timing:** one container with 4 cores, compiled Lean, five runs in one process, every second one with the ways in reverse order, the median for each request. Nothing else ran. Between the two runs the same driver differed by up to 40% on one set, and the ways within a run are compared with each other only.
