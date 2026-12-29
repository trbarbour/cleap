# Report: step CA33F (drop triples that can no longer help)

29 December 2026 · Claude for Timothy Barbour · Brief: CA33F in `doc/TASK-AGDA-CA33.md` (PR 1378) · Builds on [CA32R](REPORT-CA32R.md), [CA32D](REPORT-CA32D.md) and [CA31R](REPORT-CA31R.md) · Trace [`doc/trace/CA33F.md`](../trace/CA33F.md) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` · Sources [`agda/clients/CA33F/`](../../agda/clients/CA33F), [`agda/test/refused/CA33F/`](../../agda/test/refused/CA33F), [`agda/ca33f/`](../../agda/ca33f)

## 1. Answer

**The tail can now stop early, and with all earlier blocks nothing is lost by it. But the planes and the ring have nothing to drop.** Their tail isn't wasted: on the planes the very last of 2,899 solves still lowers the upper limit. Where blocks cross in many directions much can be dropped:

| | CA32R | Checks after 1 | After 4 | None (a full round) |
| --- | --- | --- | --- | --- |
| **40 lines in five directions:** solves | 3,800 | **2,717** | 2,764 | 3,800 |
| Cells looked up | 1,219,045 | **867,866** | 888,725 | 1,162,227 |
| ms | 583 | **382** | 406 | 591 |
| 14 + 13 + 13 planes: solves | 2,899 | 2,899 | 2,899 | 2,899 |
| Cells looked up | 1,434,069 | 1,382,817 | 1,382,817 | 1,382,817 |
| Ring of 40: solves | 77 | 77 | 77 | 77 |
| Six blocks (`falls-behind`): solves | 35 | 34 | 35 | 35 |

All four columns take those blocks that gain as the choice. The limits in the end are the same in each row.

**A check costs no read of the ledger.** What a choice still promises is one number, which goes down with each answer. So check after every solve: 4 was never better than 1.

**One restriction.** With all earlier blocks as the choice, the end is proved to be the same whatever was dropped. With those that gain it can be larger or smaller: a family of six blocks ends at 28 and not 27. It is rare: none of the 9,697 families in section 5 did, and in a further search 17 of 12,000 larger ones.

## 2. How it works

1. CA31R's questions come first, unchanged. The tail begins when there are none left.
2. For each block, CA32D chooses earlier blocks. Their pairs promise a discount if each triple has only what is certain. The client notes by how much that is more than the discount which counts already.
3. **After each answer, what the triple has beyond the certain part is taken off that number.** At 0 the choice can't win any more, whatever the other answers are. The rest of its triples is dropped.
4. When the tail is through, it is made again, first with CA31R's questions, until it is empty. So a block whose choice was dropped can get another one.

`group` says how many triples follow each check: 0, 3, or more than there are. The number and the place in the group are part of the checkpoint, so a client can stop and go on anywhere.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **Nothing is lost:** if nothing is promised any more, the choice gives no more than the discount that counts, whatever the other answers are | `nothing-lost` |
| **At rest, no other sound ledger with the same pairs has a smaller upper limit.** So two ledgers at rest agree, after many answers or few. For all earlier blocks as the choice | `Rest.no-other-lower`, `same-in-the-end` |
| The number is between the limits, for every choice, group, division into parts, and rounds | `union-around`, `union-known` |
| No question is paid twice, and none for a pair proved to be apart | `never-twice`, `never-paid` |
| **Parts with the same sum give the same client,** with what is left. More solves never widen the limits | `any-parts`, `ever-narrower` |
| Never behind CA31R's client with the same zeros and solves | `within-CA31R` |
| A client that carries more, and is asked plain questions only, does what the plain one does | `Plain.same-limits` |

**Not proved:** that a client which is done is at rest. `at-rest` is computed, and in section 5 it held for each client that was done without the number. Then every pair was solved, too, so the premise "the same pairs" holds.

## 4. Controls

All hold by `refl`. In brackets: solves given back.

| Blocks | The number | CA32R | Checks after 1 | Name |
| --- | --- | --- | --- | --- |
| **Five blocks,** all earlier, 20 solves | 15 | 13 to 15 (0) | 13 to 15 (2) | `two-saved` |
| The same with 17 solves | 15 | | 13 to 15, not at rest | `not-yet` |
| CA32R's six blocks, those that gain, 35 solves | 14 | 14 to 15 (0) | 14 to 15 (1) | `six-blocks` |
| **Six blocks, those that gain:** a larger end, 35 solves | 27 | 26 to 27 (9) | 26 to 28 (12) | `one-larger` |
| The same, all earlier | 27 | 26 to 28 (9) | 26 to 28 (12) | `one-larger` |

**A wrong count:** taking off whole answers, and not what is more than certain, drops a choice that gives 3 for a discount of 1 (`wrong-count`).

**Refused:** the same end for those that gain (`SameEnd`), and "nothing lost" for a choice that still promises 2 (`WholeAnswers`). Each has a passing neighbour. Ten faults planted in `Tail.agda` and `Rest.agda` were each refused. Two of them, a check that stops too early or forgets its number, are caught only by the lemmas about the count. They don't change any end, because the tail is made again.

## 5. Compared with exhaustive counts

[`run.py`](../../agda/ca33f/run.py) lists the rows of 9,697 families of up to eight blocks. It compares CA32R's client and three groups after every number of solves, for both choices and three settings of rounds and checkpoints. In all of them the number was between the limits, a client that was done without the number was at rest with every pair solved, and a full round gave exactly CA32R's answers. With all earlier blocks the ends were CA32R's.

With the round for the upper limit first, and checkpoints between the rounds:

| Way | Solves | Families with fewer | More | At some allowance ahead of CA32R | Done without the number |
| --- | --- | --- | --- | --- | --- |
| All earlier, CA32R | 69,052 | 0 | 0 | 0 | 1,161 |
| All earlier, **checks after 1** | 68,194 | 319 | 0 | 48 | 1,161 |
| All earlier, checks after 4 | 68,791 | 104 | 0 | 18 | 1,161 |
| All earlier, none | 69,052 | 0 | 0 | 0 | 1,161 |
| Those that gain, CA32R | 69,688 | 0 | 0 | 0 | 1,113 |
| Those that gain, **checks after 1** | 69,221 | 278 | 0 | 77 | 1,113 |
| Those that gain, checks after 4 | 69,594 | 63 | 0 | 23 | 1,113 |
| Those that gain, none | 69,688 | 0 | 0 | 0 | 1,113 |

With checkpoints after each solve the solves fall alike. There one family, with those that gain, was behind CA32R's client for some allowance, and 28 were ahead.

## 6. Counted and measured

Enough solves for all pairs and triples are allowed. "Cells" are looked up in the ledger. Counted by GHC. Median of seven rounds in ms for the whole process.

| Blocks | Way | Limits | Solves | Cells | High | ms |
| --- | --- | --- | --- | --- | --- | --- |
| **14 + 13 + 13 planes of a cube** | All earlier, CA32R | 4,006 to 4,078 | 2,899 | 1,146,381 | 404,294 | 546 |
|  | All earlier, checks after 1 | 4,006 to 4,078 | 2,899 | 1,095,129 | 404,294 | 571 |
|  | All earlier, checks after 4 | 4,006 to 4,078 | 2,899 | 1,095,129 | 404,294 | 552 |
|  | Those that gain, CA32R | 4,006 to 4,078 | 2,899 | 1,434,069 | 615,178 | 707 |
|  | Those that gain, checks after 1 | 4,006 to 4,078 | 2,899 | 1,382,817 | 615,178 | 764 |
|  | Those that gain, checks after 4 | 4,006 to 4,078 | 2,899 | 1,382,817 | 615,178 | 763 |
| **40 lines in five directions** | All earlier, CA32R | 32 to 164 | 3,924 | 1,379,804 | 433,989 | 629 |
|  | All earlier, checks after 1 | 32 to 164 | 3,036 | 1,048,668 | 333,997 | 431 |
|  | All earlier, checks after 4 | 32 to 164 | 3,076 | 1,060,989 | 338,551 | 478 |
|  | Those that gain, CA32R | 32 to 64 | 3,800 | 1,219,045 | 253,471 | 583 |
|  | Those that gain, checks after 1 | 32 to 64 | 2,717 | 867,866 | 176,158 | 382 |
|  | Those that gain, checks after 4 | 32 to 64 | 2,764 | 888,725 | 181,681 | 406 |
| Ring of 40 | Those that gain, CA32R | 640 | 77 | 18,017 | 2 | 41.4 |
|  | Those that gain, checks after 1 | 640 | 77 | 18,017 | 2 | 41.0 |
| Six blocks | Those that gain, CA32R | 14 to 15 | 35 | 3,594 | 554 | 2.20 |
|  | Those that gain, checks after 1 | 14 to 15 | 34 | 3,497 | 554 | 2.14 |
| 20 rows and 20 columns | Those that gain, CA32R | 2,160 | 400 | 123,309 | 40,059 | 52.3 |
|  | Those that gain, checks after 1 | 2,160 | 400 | 123,309 | 40,059 | 54.7 |
| Ten bits, each block says that one is 1 | Those that gain, CA32R | 896 to 1,792 | 165 | 55,254 | 10,288 | 15.3 |
|  | Those that gain, checks after 1 | 896 to 1,792 | 165 | 55,254 | 10,288 | 15.5 |

- **The planes get 4% fewer reads** although no solve is saved: what is certain is read once for each pair of the choice, and not twice.
- **On the planes the checks cost time all the same,** 8% with those that gain, in two separate runs. The counts are the same as without checks, so it isn't more work of the kinds counted here. Perhaps it is that each answer is numbered at once and not later. That isn't settled.
- **Without any check the client holds more,** 4 MB and not 0.5, since nobody looks at the number and it stays an unfinished sum. A check now and then is enough against that.
- In the other rows the times are within each other's ranges.
- "Known after" in [`recorded.txt`](../../agda/ca33f/recorded.txt) says when the limits were those of the end. For the lines that is after 2,139 of 2,717 solves. The rest proves that nothing more can be had from this choice.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.63 ms. Live data are at most 4.07 MB, measured in a further run with frequent collections. Limits of 60 s and 2 GB weren't reached. Every output was compared, and checked against a number worked out by hand. Ranges are in [`times.txt`](../../agda/ca33f/times.txt), samples in [`raw.csv`](../../agda/ca33f/raw.csv).

## 7. Limits

- **Only the choice at work is given up.** Whether another choice of earlier blocks would win is asked when the tail is made again.
- **The same end is proved for all earlier blocks only.** For those that gain it is false. There the client can also pay more than CA32R's: 5 of the 12,000 larger families, by one or two solves where I looked. That search isn't part of `run.py`.
- A tail that is needed stays as long as it is. For the planes a client that wants fewer solves needs an allowance or CA33D's certificate.
- The lines in five directions are made for this step. Real queries may look more like the planes.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the six modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca33f/run.py record'`, and `measure 7 agda/ca33f/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca33f/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca33f/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory` with this base, and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **CA33R should build on this client, with a check after every solve** (`group` 0).
2. **Use all earlier blocks where the end must not depend on what was dropped,** and those that gain where a tighter limit counts more.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
