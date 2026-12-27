# Report: step CA28A (one link for each later place of a key, behind CA19B)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA28.md` (PR 1037), CA28A · Trace [`doc/trace/CA28A.md`](../trace/CA28A.md) · Sources [`agda/clients/CA28A/`](../../agda/clients/CA28A), [`agda/test/refused/CA28A/`](../../agda/test/refused/CA28A), [`agda/ca28a/`](../../agda/ca28a), and the change in [`agda/clients/CA19B/Told.agda`](../../agda/clients/CA19B/Told.agda)

## 1. Answer

**CA19B now tells its solver CA19A's conditions about keys, and nothing changes for a reader of a plan.** The answers, their order and repetitions, the prices and the status are the same for every plan, fuel, number of answers and earlier decisions. This is proved, and compared on 3,000 compiled requests.

Until now CA19B told of each pair of places with one key that they are equal. CA19A links each later place to the first one only. For 48 places of one key that is 47 conditions instead of 1,128, and 20 requests take 11 ms instead of 214 ms. Where all keys differ nothing is lost.

Tim approved this on 27 December, on CA26E's proposal. CA26E had its own links. CA19A's `added` was there already, with its proof, so `told` is now that function and shared code has one definition less.

## 2. The conditions

| The key at a position | Before | Now |
| --- | --- | --- |
| Open, and new | None | None |
| Open, seen before at p places | One equality for each of the p | A link to the first place |
| Decided, and new | Its bit | Its bit |
| Decided, seen before at p places | Its bit, and one equality for each of the p | A link to the first place |

Conditions and price together are now the number of positions (`CA19A.Compile.number`).

## 3. What is proved

| Statement | Name |
| --- | --- |
| **Any conditions that hold exactly of the consistent rows give the solver's list,** with its order and any guards | `same-solutions` |
| So the conditions before gave the same list | `as-before` |
| The whole outcome of a plan is the same, for any fuel and earlier decisions | `same-outcome` |
| **The ordered reader gives the first q answers of that outcome,** for every q | `same-reading` |
| Its status is the same | `same-status` |

The reader is CA23G's, as it landed. `before` is CA19B's account of a plan with the earlier conditions in it, and with the same routes and prices. The price is asked before the solver, and no condition is part of it.

`told`, `told-right`, `solved`, `solved-models` and `fixed-word` keep their types, so all later theorems stand as they are.

## 4. Who notices

I checked every module that reaches `CA19B.Told`, directly or not.

| Place | What it relied on | Change |
| --- | --- | --- |
| `CA22I.Exact`, two lines | Agda found an argument by unfolding `told` | The argument is written out |
| `CA20B.Controls`, `conditions` | Three conditions for three places | Two. The earlier three are written out beside them |
| `CA20B/SameConditions`, refused | CA19A's and CA19B's conditions differ | It compares with the earlier conditions |
| CA26E's study | Its comparison with CA19B | The earlier conditions and their proof are in `CA26E.Pairs` |
| `agda/ca19b/words.py` | Two of six wrong definitions name the old code | They name the new code |
| `agda/ca19b/closure.txt` | The modules that `Told` reaches | One more: `CA19A.Compile` |
| `agda/ca22i/recorded.txt` | Entries of the solver | 1 to 13% fewer, although all its keys are different: no condition is renamed any more. `run.py` counts `CA19A.Compile` with the solver now. The intervals are the same |

No client looks into a store in a way that depends on the conditions. CA25D counts a store's open names, and its theorem holds for any store of these rows. I also made the recorded texts of 18 later studies again (CA21E, G; CA22F, G, H; CA23F, G, H, J, P; CA24I, L, Q, R; CA25F, G, H, R), and none changed.

## 5. Compiled

[`agda/ca28a/run.py`](../../agda/ca28a/run.py) builds one program twice. The second copy differs by one import, which gives the reader the conditions before. Both agree with an account in Python that tries every row, on **3,000 requests:** the first answers with their route and row, the status, the price of each block, and the number of its conditions. The plans have up to three splits on a path, blocks of up to five positions, four keys, and up to two earlier decisions. 1,482 have an earlier decision, 826 a block that can't be reached any more, 1,120 are cut, and 201 of these also have answers. In 1,218 some block has fewer conditions now, and in none it has more.

**A block of 48 positions, at most two answers.** Milliseconds for 20 equal requests in one new process: median (least to most) of seven rounds after a warm-up, the order mixed. A process without a request takes 3.50 to 3.63.

| Keys | Conditions: before, now | Before | Now | Allocated: before, now |
| --- | --- | ---: | ---: | --- |
| One key | 1,128, 47 | 213.80 (211.56 to 223.68) | **10.54** (10.30 to 11.12) | 1,032 MB, 28 MB |
| One key, decided before | 1,176, 48 | 217.99 (213.35 to 226.23) | **9.93** (9.79 to 10.88) | 1,017 MB, 27 MB |
| One key, first and last place must differ | 1,128, 47 | 217.42 (215.02 to 226.89) | **9.51** (8.74 to 9.55) | 1,028 MB, 23 MB |
| 8 keys in turns | 120, 40 | 26.93 (25.78 to 29.15) | **11.14** (10.54 to 11.65) | 112 MB, 30 MB |
| All keys different | 0, 0 | 12.94 (12.27 to 13.59) | 12.65 (12.41 to 13.49) | 9 MB, 7 MB |
| A block that is too expensive, then one key | 1,176, 48 | 221.50 (219.28 to 225.60) | **13.52** (13.15 to 14.17) | 1,020 MB, 29 MB |

**The status alone** starts no solver, before and now, and takes the same time: between 4.0 and 8.4 ms.

By GHC's counts the solver goes 1,128 steps along its store for one key instead of 53,016. Renaming conditions, 17,392 entries before, is gone. For different keys 36,848 comparisons of names remain in both, half for the price and half for the conditions. An index such as CA27D's would save the second half.

The most live data that a collection saw is under 0.1 MB now and up to 0.8 MB before. This is what GHC reports with `-t`, and it depends on when a collection runs. All rows are in `times.txt`, all rounds in `raw.csv`. Four processors. My other checks were stopped during the run. The load of 5.77 that is recorded is the average of the minute before.

## 6. Controls

| Case | Numbers | Name |
| --- | --- | --- |
| Four places of one key: conditions before, now, and the price | 6, 3, 1. Decided before: 10, 4, 0 | `fewer` |
| Four different keys | 0, 0, 4 | `fewer` |
| x, y, x, and the two places of x must differ | No row. The status is still a cut below the price of 2 | `opposite` |
| x is drawn by the route and again in the block | Four answers at fuel 2, none and a cut at fuel 1 | `all-four` |

| Wrong account | Refused file |
| --- | --- |
| Conditions that forget a repeated key may be told too | `KeysNotTold`: 4 rows, not 2 |
| A block whose conditions contradict each other is free | `RefutedIsFree`: a cut |

Each has an accepted twin beside it. `words.py` still refuses six wrong definitions of CA19B, among them one that tells nothing of keys and one that forgets the earlier decisions.

## 7. Limits

- Finding the first place of a key still compares names with each other, so its cost grows with the square of the number of different keys.
- The times are for one block. How much a whole search gains depends on how often its blocks repeat a key.
- The stores before and now may define their names in different ways. Only the rows, the prices and the status are proved equal.

## 8. Checks

| Command | Result |
| --- | --- |
| `agda/scripts/check.sh` | Passed. The parts were run separately on one machine, side by side with other checks. One part gave no verdict at first, because the shell had lost the number of a process, and passed when repeated |
| `agda/caf2/run.sh roots`, for the roots of CA19B, CA26E and CA28A | Passed. The modules reach only the core's builtins |
| `python3 agda/ca28a/run.py check` and `time`; `python3 agda/ca19b/words.py` | As above. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole.

**Proved:** section 3 for all cases. **Tested:** section 6 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** entries. **Measured:** the times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.
