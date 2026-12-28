# Report on step M159: packing inside a confirmation command

Brief: `doc/TASK-LEAN-AFTER-1201.md`, M159 (PR 1258). Base: c0e7d49f9158c8249a417565d5e62a1fa2ca18a7. Theory and commands: `Cleap/Bridge/M159Confirm.lean`. Tests: `M159Tests.lean`. Trace: `doc/trace/M159.md`. Measurement: `scripts/m159`. **No public command, limit or default changes.**

## 1. Result

**The gain of step M150 is still there in a whole command, and it passes the thresholds.** From 45 lines on, a confirmation takes 16 to 34% less time on every bakery and exam request, with today's evidence as users write it.

| Whole command with parsing, ratio to `#logic_neg_confirm` | Always pack (`packed`) | Pack by a rule (`picked`) | Threshold |
| --- | ---: | ---: | ---: |
| Bakery and exams, 45 to 113 lines, 11 requests | 0.63 to 0.84 | **0.66 to 0.84** | at most 0.90 on each |
| of these, the 4 that no version had seen before | 0.63 to 0.84 | 0.66 to 0.84 | |
| 623 short derivations together | 0.989 | 0.990 | at most 1.02 |
| 62 dense requests and ones that fill up | 0.87 to 1.31 | 0.85 to 1.13 | losses are named |
| Medians that lose more than 100 ms | 20, up to 635 ms | 4, by chance (section 4) | each is named |

- **The user sees no difference.** The evidence, the theorem, the axioms and the words of each refusal are the same. That is proved for the verdict, and compared for each measured request and for wrong evidence.
- **Always packing costs time on dense evidence**, up to 31% and 0.6 s. No recorded application is dense.
- **The rule avoids that**: the kernel packs only if at least half of the numbers in the lines are 0. It decides time and nothing else, because the theorem doesn't depend on the check.
- **The first counted run found a defect in my rule**, which I repaired (section 3). The rule itself didn't change.
- Memory above the loaded program falls from 660 to 419 MiB for 91 days and from 679 to 512 for 8 exams.

**Recommendation.** Use `picked` in `#logic_neg_confirm`. It passes both thresholds, and where it doesn't gain it runs the check of today. That changes a public command, so it is Tim's decision.

## 2. What was built

- `confirmPacked` and `confirmPackedAny` are step M19's checks for one value and for every value, with step M150's `checkPackedFast` for derivations. Other evidence, such as a rule, goes to today's check. **They are equal to today's checks** (`confirmPacked_eq`, `confirmPackedAny_eq`), by `propext` and `Quot.sound`.
- `packedCheck` has the kernel compute the packed check, and turns that into today's statement. So the user's theorem has the same type (`M159Tests`, "The user's theorem").
- `runWith` is `M19Confirm.runConfirm` with the check as an argument. The messages, the reasons and the handling of a stopped check are its own.
- `#m159_confirm` always packs and `#m159_picked` uses the rule. Both are experimental.

`M159Tests` runs the three commands on the same request and compares messages, statement and axioms, and that a refusal leaves nothing behind: right evidence, a wrong first, middle and last line, two wrong lines, a wrong end, a missing row, rows that are too narrow or too wide, evidence about one value where every value is asked, a table without the rule, a rule as evidence, and a check that stops at the recursion depth or the heartbeats.

## 3. The rule, and its defect

**The rule:** pack if the lines have a written number, and at least half of the written numbers are 0. Evidence that is a call of a function shows no numbers and is checked as today. That loses the gain there, but the public command takes evidence as `#logic_neg_find` prints it, which is written out.

It was fixed before the counted run, from a trial. In that trial all requests with half or more zeros were at least as fast packed, and nearly all others were slower.

**The defect.** In the first counted run `picked` gained nothing on the wide bakeries. Lean elaborates a list of more than about forty elements as parts bound by `let`, and my count didn't look into those. It saw no number and used today's check. The answers were right, since the rule can't change them. The count now looks into `let`. A test has such lists (`M159Tests`, "A long list"), and the measuring program compares the count with the text for each request.

I stopped that run, added a third set of requests that nothing had seen, wrote this into `scripts/m159/PROTOCOL.md`, and measured all long requests again. The first run's times are kept (`first-run-1.tsv`, `held-run-1.tsv`). `packed` has the same ratios in both runs, 0.80 to 0.91 there from 45 lines on. No short derivation has a list cut into parts, so those stand from the first run.

## 4. Times

Medians of three on an otherwise idle machine, in ms, with Lean's limits off. All requests are in `scripts/m159/recorded.txt`, and each time in the `.tsv` files beside it.

| Request | Lines | Today | `packed` | `picked` | Ratio | Kernel's check, today | `picked` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10 days | 11 | 115 | 90 | 91 | 0.79 | 75 | 66 |
| 28 days | 29 | 463 | 363 | 362 | 0.78 | 351 | 245 |
| 45 days (held out) | 46 | 1,711 | 1,430 | 1,296 | 0.76 | 910 | 548 |
| 50 days (unseen) | 51 | 2,596 | 1,648 | 1,725 | 0.66 | 996 | 641 |
| 56 days | 57 | 2,691 | 2,149 | 1,936 | 0.72 | 1,298 | 799 |
| 63 days (unseen) | 64 | 3,480 | 2,799 | 2,876 | 0.83 | 1,663 | 997 |
| 70 days (held out) | 71 | 4,168 | 3,434 | 3,290 | 0.79 | 1,833 | 1,196 |
| 77 days (unseen) | 78 | 5,178 | 4,112 | 4,245 | 0.82 | 2,242 | 1,417 |
| 84 days | 85 | 5,980 | 4,793 | 5,024 | 0.84 | 2,876 | 1,688 |
| 91 days (held out) | 92 | 7,449 | 6,014 | 5,782 | 0.78 | 3,215 | 1,873 |
| 5 exams | 25 | 492 | 444 | 461 | 0.94 | 308 | 264 |
| 6 exams (held out) | 41 | 1,185 | 999 | 973 | 0.82 | 895 | 696 |
| 7 exams | 61 | 2,856 | 2,341 | 2,302 | 0.81 | 1,829 | 1,320 |
| 8 exams (held out) | 85 | 5,378 | 4,232 | 4,355 | 0.81 | 3,373 | 2,586 |
| 9 exams (unseen) | 113 | 9,988 | 8,383 | 8,423 | 0.84 | 6,215 | 4,915 |

**The kernel's check falls by 21 to 42% on the long ones, the whole command by less**, because elaborating the evidence takes about as long as the check. For 91 days it is 3.4 s of 7.4. That part is the same for all commands. Step M150 saw it fall to a tenth if the zeros aren't written at all, which needs another form of evidence.

**Losses over 100 ms at the median.**

- `packed`: 19 dense requests, and `fill-80-19` by 135 ms. The largest are 635 ms on 3.7 s (72 unknowns, 9 in 10 not zero) and on 4.6 s (80 unknowns, no zero).
- `picked`: `dense-48-100` +108 on 2,037, `dense-80-35` +169 on 2,645, `dense-80-100` +249 on 4,606, `dense-72-90` +288 on 3,717. At most 6% of the numbers in their lines are 0, so the rule ran today's check there. **The two commands then do the same work**, and in the runs by parts their checks took 0.94 to 1.02 of today's. So a median of three scatters by up to 8% on this machine, and single ratios above should be read so.

**A wrong line** was measured once per command, and there single differences of up to 0.4 s went both ways on long requests. So I repeated the wrong first line five times on the five long requests where one looked slower: 50, 70 and 77 days, 7 and 8 exams. The medians of `packed` and `picked` are within 50 ms of today's, in either direction (`scripts/m159/early.tsv`). With the last line wrong, `picked` takes 0.82 to 0.96 of the time on the bakeries and exams from 45 lines on.

**Under Lean's usual limits** all 240 commands accept, over 80 long requests.

## 5. Commands and checks

    LAKE_ARTIFACT_CACHE=false scripts/m159/run.sh DIR      # about an hour, on an idle machine
    python3 -B scripts/m159/summary.py                     # the tables, from the .tsv files

Done here on the base above: the whole build (3,362 jobs, no warning), `lake test`, `coverage`, `inventory`, the seven `scripts/check-*.sh`, `value_readers.py`, `import-bounds.py` and `mypy --strict` on both programs (with `MYPYPATH=scripts/m121`). Left to CI: the self-tests of the checks (`scripts/test-checks.sh`), the second kernel and the combined build with current `main`.

## 6. First unmet obligation

**The kernel still reads the request's rows with their zeros.** The query's guards become dense rows, and each use packs one again. Rows made without zeros from the guards need a proof that they are the same rows. After that, elaborating the evidence is the largest part, and only another form of evidence makes it shorter.
