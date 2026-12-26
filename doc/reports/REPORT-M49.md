# Report: step M49 (small boxes for a while, then splits, with one budget)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-654.md`, M49 (PR 692) · base: main 790d90cb, Lean 4.36.0 · program: `Cleap/Bridge/M49Turns.lean` · tests: `M49Tests.lean` · measurement: `scripts/m49` · trace: `doc/trace/M49.md`

**A short prefix of boxes is worth keeping, and 200 numbers is a good length.** It saves 43% of the time where solutions are small, and costs 8% where they are far from 0. It loses no result with the budget of 30,000.

- **On step M34's 3,106 requests** a prefix of 2,000 is best: 3,082 results in 343 ms, against 3,051 in 766 ms for `dive` alone. With 200 it is 3,068 in 434 ms.
- **On the 800 distant requests** only a prefix of 20 pays, by 5%. With 200 the time is 8% more, and with 2,000 it is 2.4 times as much. The results are the same 799.
- **With a tenth of the budget a long prefix costs results.** Of the distant requests 2,000 numbers lose 76, and 200 lose 3.
- **The numbers that a client sees change.** With a prefix of 200 they differ from those of `dive` for 44% of the first set and 33% of the second. All are results of the original term.

No rule, table, command or default is changed.

## 1. The program

| Design choice | Instead of | Why |
| --- | --- | --- |
| One budget: a number tried costs 1, a simplex step 15 | a limit for each search | a prefix in vain has to be paid for. 15 is the ratio of the times in `REPORT-M40` |
| `Run` keeps the work of the two searches apart | one sum | what was in vain can be seen |
| The numbers have an `Origin`, boxes or `dive`, and there is no third | a text | numbers from outside can't be counted as found |
| A prefix of 0 leaves the boxes out | boxes with no budget | then it is `dive` by definition, and the comparison has a fixed point |

What is proved, for every request, budget and prefix:

| Theorem | Says |
| --- | --- |
| `turns_cost` | the work of both searches together stays within the budget |
| `turns_zero` | without a prefix this is `dive` with the whole budget |
| `turns_first` | numbers in the prefix end the program |
| `turns_then` | otherwise the reply is that of `dive`, with what the prefix left |
| `turns_origin` | there is an origin exactly where there are numbers |
| `turns_sound`, `turns_value` | what was found is a result of the original term |
| `turns_excl` | a request without a result is never answered |

## 2. Results with equal budgets

The budget is 30,000, which is 2,000 steps of `dive`. The times go from the term to the answer of the check on the term, after step M30's stop. All was fixed before the first run (`scripts/m49/PROTOCOL.md`).

**Step M34's sets, 3,106 requests**

| Way | Results | Time, all | Median | 95% | 99% | Most |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `dive` alone | 3,051 | 766 ms | 63 µs | 0.61 ms | 5.4 ms | 17 ms |
| prefix 20 | 3,056 | 597 ms | 12 µs | 0.53 ms | 5.3 ms | 13 ms |
| prefix 200 | 3,068 | 434 ms | 11 µs | 0.35 ms | 3.8 ms | 13 ms |
| **prefix 2,000** | **3,082** | **343 ms** | 11 µs | 0.45 ms | 1.9 ms | 12 ms |
| boxes alone | 3,043 | 772 ms | 11 µs | 0.49 ms | 8.5 ms | 15 ms |
| step M34's splits, 833 steps | 3,069 | 1,658 ms | 128 µs | 2.3 ms | 6.3 ms | 17 ms |
| the same with 2,000 steps, outside the budget | 3,078 | 1,863 ms | 124 µs | 2.3 ms | 9.4 ms | 31 ms |

**Distant solutions, 800 requests**

| Way | Results | Time, all | Median | 95% | 99% | Most |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `dive` alone | 799 | 179 ms | 118 µs | 0.53 ms | 2.4 ms | 6.8 ms |
| **prefix 20** | 799 | 170 ms | 103 µs | 0.54 ms | 2.4 ms | 6.9 ms |
| prefix 200 | 799 | 193 ms | 135 µs | 0.62 ms | 2.5 ms | 6.9 ms |
| prefix 2,000 | 799 | 428 ms | 0.49 ms | 1.4 ms | 3.1 ms | 7.4 ms |
| boxes alone | 467 | 3,209 ms | 1.6 ms | 13 ms | 17 ms | 23 ms |
| step M34's splits, 833 steps | 797 | 518 ms | 0.37 ms | 2.1 ms | 4.9 ms | 9.9 ms |
| the same with 2,000 steps, outside the budget | 799 | 505 ms | 0.34 ms | 2.1 ms | 4.9 ms | 16 ms |

- **By the rule fixed before the run** the prefix is 2,000 for the first set, and 20 for the second.
- **Between two whole runs** the times differ by up to 19%. The ratios between the ways hardly change: 20 numbers save 5% and 6% on the distant set, and 200 cost 8% both times.
- **The tail decides the sums.** On the first set `dive` spends 287 of its 766 ms on 55 requests that it doesn't answer.

## 3. Overlap, fallback and changed numbers

| | First set | Distant |
| --- | ---: | ---: |
| Found by both searches alone, with 30,000 | 3,007 | 467 |
| Only by boxes | 36 | 0 |
| Only by `dive` | 44 | 332 |
| By neither | 19 | 1 |
| Numbers that the boxes need, where they find a result: median, 95% | 10, 761 | 27, 16,598 |
| Steps that `dive` needs: median, 95% | 23, 130 | 26, 104 |

The names of the requests are in the output of `summary.py`, up to twelve in each group, and all of them in the runs.

| Prefix | First set: `dive` follows | It finds | Numbers changed | Distant: `dive` follows | It finds | Numbers changed |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 20 | 1,121 (36%) | 1,071 | 1,017 of 3,051 | 570 (71%) | 569 | 211 of 799 |
| 200 | 418 (13%) | 380 | 1,336 | 507 (63%) | 506 | 264 |
| 2,000 | 141 (5%) | 117 | 1,422 | 437 (55%) | 436 | 324 |

- **With 30,000 no prefix loses a result of `dive`.** They gain 5, 17 and 31 on the first set, and none on the other.
- **The new numbers are smaller, if anything**: with 200 the largest numbers add up to 23,269 instead of 26,648 on the first set.

**With a budget of 3,000** (200 steps of `dive`) a prefix in vain hurts:

| Prefix | First set: results | Gained, lost | Distant: results | Gained, lost |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 2,979 | | 784 | |
| 20 | 2,992 | 14, 1 | 784 | 0, 0 |
| 200 | **3,026** | 51, 4 | 781 | 0, 3 |
| 2,000 | 3,024 | 87, 42 | 709 | 1, 76 |

## 4. Whether to keep a prefix

**For solutions near 0: yes, and 2,000 is better than 200.** For distant ones a prefix is nearly without value: 20 numbers pay for themselves, and more don't.

**If one length has to serve both, it depends on the mixture**, which I don't know for real queries. From the times above, for a request of each kind:

| Choice | Is better if this share of the requests is like the first set |
| --- | ---: |
| 20 rather than none | always, on these sets |
| 200 rather than 20 | more than about 35% |
| 2,000 rather than 200 | more than about 91% |

So 200 is a choice that does well on both: 8% slower than none on the distant set, and 43% faster on the first. That was step M40's guess (P2), now timed.

## 5. Requests without a result, exhaustion, and numbers from outside

| Case | Reply |
| --- | --- |
| **An inconsistent request** (`stalled`), with prefixes of 0, 20 and 200 | open, and nothing was used up. For every budget and prefix nothing is found (`inconsistent`) |
| **An exhaustion**: `drifting`, which has no result, with a budget of 1,500 | open, and the budget is used up (`exhausted`) |
| **A prefix that costs the result**: `A:4745` with a budget of 210 | found without a prefix. After 5 numbers in vain one simplex step is missing (`shared`) |
| A prefix of 11 where 12 are needed | `dive` follows (`cutoff`) |
| Numbers from Z3 for `G:1381`, `K:593` and `K:1141` | the term accepts them. They come in by `given`, and are counted for no way (`supplied`) |

Eleven of the 3,106 requests have no result, by the evidence of step M34. No way "finds" any of them. Of the 55 that `dive` leaves open with 30,000 the reply is "used up" for 47.

## 6. What this suggests

- **P1. If numbers are searched after step M30's stop, use this program with a prefix of 200 and a budget of 30,000.** It replaces P1 and P2 of `REPORT-M40`.
- **P2. Choose the prefix by the size of the constants, if that is wanted.** The two sets differ in their constants (nearly all up to 40, and up to 1,000), and a prefix of 20 for large ones would avoid the 8%. I haven't tried such a rule.
- **P3. A client that shows numbers should not rely on which ones.** They depend on the prefix.

All systems are generated. These sets say nothing about how often users' queries are of either kind.

## 7. Checks, trusted inputs, and what is open

**Commands:** `scripts/m49/run.sh DIR` (about three minutes, after `lake build`).

| What | By |
| --- | --- |
| Each result, on the original term | the check of the steps M26 and M21, in every run |
| All of them again, put into the guards; the budget; the prefix against the boxes alone, and the rest against `dive` alone | `summary.py`, without Lean |
| The program itself, on small examples | Lean's kernel (`M49Tests`) |

**Timing:** one container with 4 cores (Xeon, 2.1 GHz) and nothing else running, compiled Lean. For each request the median of seven repeats, with the order of the ways turned round each time. For step M34's splits the time of step M30's finder is taken away.

**Run locally**, all with exit code 0, on Lean 4.36.0, after merging main 33310d4: `lake build --wfail` (2,317 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m49/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M49Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the compiled runs also the compiler, and `summary.py` checks their numbers by other code. **From outside:** the numbers of three requests, by Z3 in step M40.

**Open:** the rate of 15 is a measured ratio on one machine. A rate far from it would divide the budget differently, and the times would change little where results come early.
