# Report: step CA38H (the direct count uses what is known to be empty)

1 January 2027 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA38.md` (PR 1701), CA38H · Builds on [CA37G](REPORT-CA37G.md) and [CA38G](REPORT-CA38G.md) · Trace [`doc/trace/CA38H.md`](../trace/CA38H.md) · Base `689920221274b8282102c3add399abfbc0aca290` · Sources [`agda/clients/CA38H/`](../../agda/clients/CA38H), [`agda/test/refused/CA38H/`](../../agda/test/refused/CA38H), [`agda/ca38h/`](../../agda/ca38h)

## 1. Answer

**The direct count can use each pair and triple that an earlier client found empty, and each use saves exactly one solve.** The limits stay safe, and a finished count is exact. This is proved for every family, every budget and every ledger that a landed client leaves.

**It pays after an ordinary client.** Twelve rings of four need 132 solves and not 1,188, and the whole request takes 15 ms and not 24 ms. The client notices most of those empty pairs without a solve.

**It gains little where empty pairs are cheap to solve or rare.** A look at the view costs about 2 µs for 48 to 64 blocks. Nine blocks that all share something take about 1 ms longer, out of 27. A long list of answers from elsewhere costs more to check and store than it saves for such small blocks (section 7).

No change to CA37G or to a default is proposed.

## 2. What runs

A view has one cell for each two blocks. It says whether they share nothing, and with which third block they share nothing. It holds no count and no joint block. So a missing entry or a positive count can't stand for one: there is nothing to read.

The walk is CA37G's. Before each solve it asks whether the two members are known to share nothing. If so, it goes on as after a solve that found nothing, and no solve is made. All choices that contain the pair or triple are gone with it.

Each turn has **two credits**, one for solves and one for known answers. The walk stops if it needs a credit that is used up. A known answer takes nothing from the first credit.

| Module | Content |
| --- | --- |
| `View` | The view, from a ledger or from a list of answers |
| `Skip` | The walk with two credits |
| `ViewRight`, `FromLedger` | When a view is right. A sound ledger gives a right one |
| `Landed` | The walk beside CA37G's, for any members |
| `OfBlocks` | The theorems for every family of blocks |
| `After` | The same after CA33F's or CA35S's client |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison prints. Not in the verified core |

## 3. Where a view comes from

**From a ledger.** A pair counts as empty if its upper limit is 0, and a triple if it was solved and has the number 0. The ledger of an ordinary client is sound whatever credit it had, so this view is right (`ledger-true`, `view-true`).

**From a list of answers.** An answer 0 is dropped if the list has a positive answer for the same blocks, in any order. The result is right if each answer is right or stands beside a right one for the same blocks (`answers-true`). A false 0 that stands alone isn't found out. The theorems then don't apply, and the number can be wrong (`false-zero`).

Entries are stored for every order of their blocks.

## 4. What is proved

| Statement | Name |
| --- | --- |
| **From safe limits and a right view the limits are safe after any turns** | `OfBlocks.around`, `After.around` |
| **If the work is done, both limits are the number** | `counted-right` |
| **CA37G with some credit leaves the same work, and has paid for the solves and the used answers together.** There the used answers are solves that find nothing | `as-before` |
| A known answer does to the work what the solve would do | `known-step` |
| **Each use makes CA37G's measure smaller** | `drop-need` |
| If both credits are as large as the measure, the work is done | `enough-of-both`, `one-turn` |
| A walk stops only if it is done or a credit is used up, and never uses more than its credits | `why-stopped`, `within-credit` |
| What the view says of two members is true | `apart-right` |

## 5. Controls

S: solves. U: known answers that were used. E: solves that found nothing.

| Case | Number | Without answers: S, U, E | With them | Name |
| --- | ---: | --- | --- | --- |
| **Four blocks that share nothing, all six pairs known** | 8 | 6, 0, 6 | 0, 6, 0 | `dense` |
| **Four blocks with one empty pair** | 8 | 10, 0, 3 | 7, 3, 0 | `few-zeros` |
| The same blocks in another order | 8 | 8, 0, 1 | 7, 1, 0 | `other-places` |
| The pair named the other way round, or twice | 8 | | 7, 3, 0 | `either-order` |
| An entry for a block that isn't there, a positive answer | 8 | | 10, 0, 3 | `silent` |
| Four blocks that share nothing, one pair known and five without an entry | 8 | 6, 0, 6 | 5, 1, 5 | `silent` |
| 0 and 4 for the same pair, in both orders | 8 | | 10, 0, 3 | `conflicts` |
| **Three blocks that are empty only together**, in all six orders of the names | 6 | 4, 0, 1 | 3, 1, 0 | `all-orders` |
| No credit for known answers, and none for solves | 8 | | Stops at 2 to 8, and ends with 8 | `credits` |
| A false 0 for two blocks that show 6 together | 6 | | Says 8 | `false-zero` |

One empty pair is met once for each open union that holds both blocks. So one answer can save several solves. CA38G shows that these are different choices.

| Wrong account | Refused file |
| --- | --- |
| A positive answer says that two blocks share nothing | `PositiveIsZero` |
| A 0 is right without a proof | `FalseZero` |
| A used answer is a paid solve | `UsedIsPaid` |

Each refused file has a neighbour in it that is accepted. I also planted sixteen faults in copies of the definitions, such as a used answer that counts as a solve or a triple stored in one order only. Agda refused all of them.

## 6. Compared

[`agda/ca38h/run.py`](../../agda/ca38h/run.py) compares the program with CA37G's model in Python. The model uses a known 0 exactly if some known empty pair or triple lies inside the next choice. So it also checks that the program misses none.

**9,500 families agree,** each with answers from elsewhere and after the client, at once and in turns. After the client both counts get the same credit and start from the same limits.

| Families | Number | CA37G's solves | Solves | Used answers | Narrower than CA37G | Wider |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| CA35F's comparison, answers from elsewhere | 8,000 | 43,210 | 38,021 | 5,189 | | |
| The same families after the client | 8,000 | 13,890 | 12,025 | 2,511 | 200 | 0 |
| 5 to 9 blocks, of which some four share a tuple, answers from elsewhere | 1,000 | 39,168 | 34,796 | 4,372 | | |
| The same after the client | 1,000 | 13,953 | 12,960 | 1,856 | 88 | 0 |
| With repeated blocks and an empty one, answers from elsewhere | 500 | 28,116 | 25,020 | 3,096 | | |
| The same after the client | 500 | 8,780 | 8,244 | 1,032 | 41 | 0 |

With a small credit the count gets further, and 329 of these families end with narrower limits. None ends with wider ones, but that is observed and not proved.

## 7. Larger inputs

Both counts get the same family, the same limits and credit for all work. So both end with the number, and no width remains. One empty solve makes one joint block.

| Input | Blocks | Way | Solves | Used | Places passed | Time in ms, median (range) | Allocated MB | Live MB |
| --- | ---: | --- | ---: | ---: | ---: | --- | ---: | ---: |
| 12 rings, after the client with credit 0 | 48 | CA37G | 1,188 | 0 | 0 | 23.84 (23.40-24.89) | 78.99 | 1.12 |
|  |  | with the ledger | 132 | 1,056 | 58,272 | 15.36 (14.89-15.91) | 30.57 | 1.12 |
| 12 rings, after the client with all it wants | 48 | CA37G | 1,188 | 0 | 0 | 59.95 (59.41-67.34) | 131.09 | 1.12 |
|  |  | with the ledger | 132 | 1,056 | 58,272 | 51.29 (50.41-52.09) | 82.48 | 1.12 |
| 12 fives in which four share something, after the client with all it wants | 60 | CA37G | 1,464 | 0 | 0 | 107.31 (106.61-110.19) | 212.39 | 2.02 |
|  |  | with the ledger | 132 | 1,332 | 90,036 | 97.86 (95.94-100.70) | 153.16 | 2.02 |
| 16 fours with a common triple, after the client with all it wants | 19 | CA37G | 236 | 0 | 0 | 12.98 (12.55-13.34) | 29.78 | 0.29 |
|  |  | with the ledger | 116 | 120 | 5,745 | 11.99 (11.82-12.18) | 24.39 | 0.33 |
| The same with long hidden names, after the client with all it wants | 19 | CA37G | 236 | 0 | 0 | 251.50 (247.93-258.91) | 1210.76 | 2.41 |
|  |  | with the ledger | 116 | 120 | 5,745 | 250.87 (247.79-256.05) | 1205.37 | 2.44 |
| 9 blocks that all share something, after the client with credit 60 | 9 | CA37G | 502 | 0 | 0 | 27.38 (27.11-28.04) | 93.18 | 2.19 |
|  |  | with the ledger | 502 | 0 | 5,486 | 28.30 (27.77-28.82) | 95.74 | 2.18 |
| 12 rings, answers given | 48 | CA37G | 1,188 | 0 | 0 | 16.23 (16.10-16.63) | 65.51 | 0.49 |
|  |  | no answer | 1,188 | 0 | 58,272 | 18.25 (17.82-18.33) | 68.80 | 0.51 |
|  |  | 20 zeros | 1,168 | 20 | 58,272 | 19.24 (18.86-19.54) | 68.09 | 0.53 |
|  |  | all zeros | 132 | 1,056 | 58,272 | 20.65 (20.23-21.24) | 34.26 | 0.59 |
|  |  | all zeros, and a false 0 beside each other answer | 132 | 1,056 | 58,272 | 24.22 (23.69-24.73) | 38.14 | 0.59 |
| 9 blocks that all share something, answers given | 9 | CA37G | 502 | 0 | 0 | 25.91 (25.71-26.41) | 89.46 | 2.20 |
|  |  | no answer | 502 | 0 | 5,486 | 27.05 (26.61-31.60) | 90.01 | 2.19 |
|  |  | 36 positive answers, and a false 0 beside each | 502 | 0 | 5,486 | 26.69 (26.23-27.06) | 90.22 | 2.20 |
| 64 blocks that share nothing, answers given | 64 | CA37G | 2,016 | 0 | 0 | 14.31 (14.18-14.64) | 56.01 | 0.33 |
|  |  | no answer | 2,016 | 0 | 131,040 | 18.13 (17.88-18.45) | 62.86 | 0.34 |
|  |  | 100 zeros | 1,916 | 100 | 131,040 | 19.10 (18.53-25.73) | 61.92 | 0.41 |
|  |  | all zeros | 0 | 2,016 | 131,040 | 41.42 (41.24-42.11) | 52.40 | 0.78 |

- A time is a whole process for one request, with reading, printing and the client. Starting and stopping take 0.66 ms. There were seven rounds in mixed order after a warm-up, on an idle virtual machine with an Intel Xeon at 2.6 GHz. Live data comes from one more run with frequent full collections. None reached the limits of 60 s and 2 GB.
- All rows with ranges are in [`times.txt`](../../agda/ca38h/times.txt), the raw samples in [`raw.csv`](../../agda/ca38h/raw.csv), and all counts in [`recorded.txt`](../../agda/ca38h/recorded.txt).

**Cost of a look.** With no answer at all, the count does the same solves as CA37G's and asks the view each time. For the rings that is 2.0 ms for 1,188 looks, and for the 64 blocks 3.8 ms for 2,016. So a look costs 1.7 to 1.9 µs, tags included. It passes about one place for each block, in a row and then in a cell.

**An empty solve of these small blocks costs 7 to 10 µs.** The ledger saves that for each use, less the look. Hidden names would make a solve dearer, but there the large joint blocks take nearly all the time: 251 ms with and without the view.

**A list of answers from elsewhere isn't worth its price here.** For 1,056 zeros the request is 4 ms slower than CA37G's count, and for 2,016 zeros 27 ms. Each 0 is compared with the whole list, to see whether another answer denies it, here in 4.1 million steps. That grows with the square of the list. A client's ledger doesn't need that step.

## 8. Limits

- The gain after a client is between blocks that are far apart. **CA37R takes a family apart into regions first and then never asks for such pairs.** With regions, a view can only help inside one region. That wasn't measured here.
- The view gives no positive count. A client's work on pairs that do share something is paid again by the direct count.
- That the program finds every known 0 inside a choice isn't proved. The model checks it.
- That better limits follow from the same credit isn't proved.
- The theorems are about clients that run in Agda with a sound ledger. Answers that come from outside need the premise in section 3.

## 9. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=689920221274b8282102c3add399abfbc0aca290 agda/scripts/check.sh` | Part `clients` passed, and this step's refused files by the script's own function. The inventory gate passed. The whole part `roots` and the study groups were left to CI |
| `agda/caf2/run.sh roots` with the eight modules named in `agda/ca38h/roots.txt` | Passed. They reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca38h/run.py record'`, and `measure 7` | As in sections 6 and 7. By hand, not in CI |
| `python3 -m mypy --strict agda/ca38h/run.py` | Passed |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole.

**Proved:** section 4 for all cases. **Tested:** the closed cases of section 5 inside Agda, and the finite comparisons of sections 6 and 7. **Trusted for sections 6 and 7 only:** the parts of the program that read and print, Agda's compiler, GHC and the Python accounts.
