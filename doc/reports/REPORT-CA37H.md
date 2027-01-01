# Report: step CA37H (delayed regional work under control)

31 December 2026 · Claude for Timothy Barbour · Brief: CA37H in `doc/TASK-AGDA-CA37.md` (PR 1637) · Builds on [CA36S](REPORT-CA36S.md) and [CA36H](REPORT-CA36H.md) · Trace [`doc/trace/CA37H.md`](../trace/CA37H.md) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` · Sources [`agda/clients/CA37H/`](../../agda/clients/CA37H), [`agda/test/refused/CA37H/`](../../agda/test/refused/CA37H), [`agda/ca37h/`](../../agda/ca37h)

## 1. Answer

**Yes. Bring the parts up to date after each 16th solve, and only settle who is in which part. Then the memory stays small, time hardly changes, and every answer is exactly that of CA36S.** The agreement is proved for any pace and at any look, also after a part was cut. No question is asked in addition.

| One look in the end | CA36S: work waits | Who is in which part, each 16 solves | All limits too, each 16 solves |
| --- | --- | --- | --- |
| Twelve regions, 1,854 solves: live data, MB | 6.0 | **1.1** | 4.9 |
| Time, ms | 599 | 631 | **15,802** |
| 40 planes, 2,899 solves: live data, MB | 5.3 | **1.1** | 1.9 |
| Time, ms | 1,051 | 1,033 | **8,156** |

**A fully strict update is the wrong remedy.** It works out limits that nobody reads. After each single solve it was stopped after a minute.

A *part* is a set of blocks that CA36S keeps together, with the sum of the limits of its regions. In CA36S the work on the parts waits until the caller looks.

## 2. How it works

The caller chooses two things. Neither changes an answer.

| Pace: after which solves the parts are brought up to date | |
| --- | --- |
| `waiting` | None. This is CA36S |
| `each-of k` | Each k-th, counted over all parts of the credit |
| `doubled` | 1, 3, 7, 15 and so on |

| Amount: how much is worked out then | What may still wait |
| --- | --- |
| `shape`: who is in which part | The limits of a part, and with them one ledger for each part |
| `full`: the limits of each part too | Nothing |

**Forcing is a parameter of the client.** All that the proofs use is that `force x f` equals `f x`. The program puts `primForce` in its place, and `primForceLemma` is that law. So the core doesn't import `Agda.Builtin.Strict`, and what is proved is what runs.

## 3. What is proved

For any pace, any amount and any lawful `force`:

| Statement | Name |
| --- | --- |
| **At each look the client is in just the state of CA36S's,** also after a part was cut. So the limits, the parts, the paid questions, the probes and the credit left are the same, and no solve is added | `same-client`, `same-views` |
| The same for each part of the credit between two looks | `run-is` |
| For CA27F's blocks the limits are those of a fresh reading by CA36D | `paced-agrees` |
| They always hold the number of the union | `paced-around` |
| **With the pace `each-of k`, fewer than k solves are ever waiting** | `never-behind` |

`never-behind` is about the pace, that is, when the parts are handed to `force`. That `primForce` then does the work is behaviour of the compiled program. No proof can say it, so it is counted.

## 4. A trap that no proof sees

**The first version did none of its work ahead, and all proofs and all comparisons passed.** Finished work left a value of a data type with one constructor behind. Agda's compiler erases every function into such a type, since there is only one possible result. So the call to `primForce` stayed, and what it was to work out was gone.

The counts showed it: "all limits after each solve" read no more cells than CA36S. Now finished work leaves a `Bool`. `run.py` fails unless the functions that do the work are entered. Earlier steps that use `primForce` this way return numbers, so none has this fault.

## 5. Controls

All hold by `refl`, on CA36S's five blocks on two sides, where the tenth solve cuts a part.

| Case | Name |
| --- | --- |
| Limits before and after the cut, with a look after each solve | `each-solve` |
| One look before the cut and one behind it | `in-between` |
| One look in the end | `at-the-end` |
| How many solves wait at each look, for two paces | `on-time`, `at-doubled` |

**Refused:** that working ahead shows the cut one solve before its pair has an answer (`TooFewSolves`), parts that are up to date before their turn (`NotItsTurn`), and a `force` without the law, which drops the work (`DropsWork`). Each has a passing neighbour. Fifteen faults were planted in the code that computes, one at a time in a copy. All were refused: thirteen by the general proofs, one by the check that recursion ends, one by a control.

## 6. Compared

[`run.py`](../../agda/ca37h/run.py) takes 16,593 families of five blocks on three bits (every fourth of those that stand for all), 8,197 others with up to six blocks, and 1,500 with two sides. Each goes through CA36S's client and seven ways here: never ahead, and `shape` or `full` after each solve, each third one, and the doubled ones. There is a look after each solve, and then looks at places by chance. An account from the rows of the blocks checks CA36S's own answers.

**All limits, parts, probes, credits and paid questions agreed.** In both orders of the pairs together there were 95,490 looks after a cut and 4,921 cuts between two looks, each for all ways.

## 7. Counted and measured

The looks are the same for all ways. The client may use all its solves. Times are medians of seven rounds in ms, for the whole process.

**Time**

| Request, with one look in the end | Solves | CA36S | `shape`: each solve | Each 16 | Doubled | `full`: each solve | Each 16 | Doubled |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Twelve regions | 192 | 388 | 399 | 392 | 402 | 407 | 414 | 405 |
| The same, and a bridge | 193 | 154 | 143 | 150 | 152 | 172 | 198 | 151 |
| **Twelve regions, pairs solved one by one** | 1,854 | 599 | 648 | 631 | 624 | **over 60,000** | **15,802** | 3,569 |
| **40 planes, one region** | 2,899 | 1,051 | 1,039 | 1,033 | 1,066 | **over 60,000** | **8,156** | 1,345 |

| The same with looks | CA36S | `shape`: each solve | Each 16 | Doubled | `full`: each solve | Each 16 | Doubled |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Twelve regions, after each solve | 417 | 416 | 421 | 414 | 412 | 425 | 422 |
| And a bridge, after each solve | 175 | 174 | 173 | 177 | 173 | 178 | 179 |
| One by one, each 100 solves | 722 | 758 | 740 | 711 | over 60,000 | 15,824 | 3,642 |
| Planes, each 100 solves | 1,032 | 1,030 | 1,040 | 1,066 | over 60,000 | 8,138 | 1,365 |

**Cells looked up in ledgers**

| Request | Look | CA36S | `shape`: each solve | Doubled | `full`: each solve | Each 16 | Doubled |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Twelve regions | In the end | 432,905 | 436,589 | 436,589 | 514,724 | 468,153 | 450,642 |
| The same, and a bridge | In the end | 151,015 | 151,015 | 151,015 | 267,168 | 177,407 | 167,066 |
| One by one | In the end | 761,769 | 872,457 | 825,862 | not counted | 44,900,890 | 10,275,033 |
| Planes | In the end | 1,469,124 | 1,471,009 | 1,471,009 | not counted | 22,185,633 | 2,532,109 |

- **`shape` adds 0 to 15% to the cells, and 8% at most to the median time.** Mostly the ranges of the times overlap.
- **`full` can cost any factor.** While all blocks are one region, CA36S never needs that region's limits, since one region tells nothing new. `full` works them out each time.
- **If the caller looks after each solve, all ways do the same work** to within 0.7%.
- **Looks at growing distances** (1, 2, 4, 8 and so on solves apart) give the same picture. They are in the files.

**Memory**

| Live data, MB | CA36S | `shape`: each solve | Each 16 | Doubled | `full`: each 16 | Doubled |
| --- | --- | --- | --- | --- | --- | --- |
| Twelve regions, one look in the end | 3.15 | 2.60 | 2.65 | 2.79 | 2.61 | 2.75 |
| The same, and a bridge, one look in the end | 3.23 | 2.70 | 2.75 | 2.85 | 2.71 | 2.79 |
| **One by one, one look in the end** | **6.04** | **1.10** | **1.09** | 3.35 | 4.85 | 4.86 |
| One by one, looks 1, 2, 4, 8 and so on apart | 3.49 | 1.09 | 1.09 | 3.36 | 4.80 | 4.92 |
| One by one, a look each 100 solves | 1.64 | 1.18 | 1.18 | 1.18 | 4.81 | 4.87 |
| **Planes, one look in the end** | **5.29** | **1.08** | **1.08** | 2.25 | 1.94 | 2.95 |
| Planes, looks 1, 2, 4, 8 and so on apart | 2.46 | 1.01 | 1.01 | 2.26 | 2.02 | 3.09 |
| Planes, a look each 100 solves | 1.48 | 0.96 | 0.98 | 1.09 | 1.98 | 1.72 |

- **An interval of 16 is as good as 1.** Between two turns at most 15 solves wait.
- **Growing intervals don't help much,** since the last one holds up to half of all solves. For the same reason looks at growing distances don't keep CA36S's client small.
- **`full` needs more memory than `shape`,** probably since the limits of the one large region are a large piece of work by themselves.

**Method.** The pinned Agda with its own GHC flags. The counts are GHC's own, from a separate program. For times one warm-up, then seven rounds, interleaved, on a machine where nothing else ran. Starting and stopping takes about 1 ms. The six runs of `full` after each of more than 1,000 solves were tried once each, and all were stopped after 60 s. They have no counts and no live data. Live data comes from other runs, three for each, with `+RTS -G1 -A64k -F0.1`, which collects all the time and so also near the end. Ranges are in [`times.txt`](../../agda/ca37h/times.txt), samples in [`raw.csv`](../../agda/ca37h/raw.csv), counts in [`recorded.txt`](../../agda/ca37h/recorded.txt), live data in [`heap.txt`](../../agda/ca37h/heap.txt).

## 8. Limits

- **How much memory is in use is measured, not proved.** Proved is only how many solves wait.
- **CA36H's test isn't worked on ahead of a look.** It is brought up to date where the caller looks.
- **One family with many regions, one with a bridge and one with a single region** were timed. A family whose regions stay large and open may behave in another way.

## 9. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the three refused files | Accepted, and refused with the messages they state |
| A copy of `Controls` with one wrong number, by the audit's list of roots | Refused, so the closed proofs are still checked |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca37h/run.py record'`, `measure 7 agda/ca37h/raw.csv` and `heap` | As in sections 6 and 7. By hand, not in CI. The parts were run one after the other with the same functions |
| `mypy --strict agda/ca37h/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca37h/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base d9903a84…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 6 and 7 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 10. Recommendation

1. **For a caller who may look rarely, use `Pacing` with `shape` and `each-of 16`.** The memory is then as small as with frequent looks, for about 5% more time at most.
2. **A caller who looks after each solve can stay with CA36S's `Joining`.** There is little to gain.
3. **Don't work out all limits ahead of a look.**
4. **CA37S can build on `shape`:** its queues hold one waiting ledger for each part at most.
5. **For later steps that force work: count that it happens,** and never let the work end in a type with one value.
6. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
