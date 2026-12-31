# Report: step CA36R (fourth intersections with their own budget, after an ordinary count)

31 December 2026 · Claude for Timothy Barbour · Brief: CA36R in `doc/TASK-AGDA-CA36.md` (PR 1571) · Builds on [CA36E](REPORT-CA36E.md), [CA36F](REPORT-CA36F.md) and [CA35S](REPORT-CA35S.md) · Trace [`doc/trace/CA36R.md`](../trace/CA36R.md) · Base `a0f7454ef666a74a5a3af12fc1b16250b1a5271d` · Sources [`agda/clients/CA36R/`](../../agda/clients/CA36R), [`agda/test/refused/CA36R/`](../../agda/test/refused/CA36R), [`agda/ca36r/`](../../agda/ca36r)

## 1. Answer

**After the ordinary client this step finds the number of 34% of the held-out families that the client leaves open,** 476 of 1,382. In the other 906, five blocks share too much for this sum. The step names five such blocks, and the limits stay safe.

**Of the families of five on three bits that CA35S leaves open it finds 94%,** 18,324 of 19,548. That is the number that CA36E's report predicts.

**Nothing is paid twice, and neither budget is exceeded.** That is proved for all blocks, budgets and turns, and so are the limits.

**Fours are wasted where five blocks share a tuple.** The step pays all fours that are lacking before it can name the five: 17,324 for the held-out families. In nine blocks that all share something it pays 126, and the limits don't move.

**Direct counting that skips empty intersections is faster where little is shared.** For 12 separate rings of four blocks it takes 56 ms, and the client with this step 232 ms. Where nine blocks share a tuple it takes 13 s, and the step gives up after 86 ms. That count has no theorem and no budget yet.

## 2. How it works

It starts from a ledger and limits that an ordinary client leaves behind. Each turn has two budgets, one for pairs and triples and one for fours.

| Part | What it does |
| --- | --- |
| `begin`, `look` | If the limits meet, nothing is read or paid. Otherwise CA36E's verdict is read, and its lower limit is used |
| `threes` | Pays pairs and triples that the sum lacks. One that has become known is skipped |
| `fours` | Only if nothing else is lacking: pays fours, in groups by a plan of CA36F |
| `Stand` | Settled, five named, or what is still lacking |
| `turns` | More budgets. What was paid is kept |

Without turns `begin` only reads. The step never starts a direct count.

## 3. What is proved

The ledger must be sound and the limits safe. `After` shows both for CA35S's client, with any credit and any budget for probes.

| Statement | Name |
| --- | --- |
| **The number is between the limits after any turns** | `safe`; after the client, `around` |
| If the count is settled, both limits are the number | `settled-is` |
| If five blocks are named, each four of them share something | `five-right` |
| The limits are never wider than before | `narrower-than` |
| **No two pairs or triples that are paid have the same members, nor those of one paid before** | `threes-once`; by the client and this step together, `nothing-twice` |
| **No four is paid twice** | `fours-once` |
| A turn pays at most what each budget says | `within` |
| If something is lacking and its budget isn't zero, something is paid | `goes-on`, `goes-on₄` |
| If only fours are lacking and the budget covers them, the count is settled or five are named | `fours-end` |
| The way to group the fours changes nothing in the outcome | `any-groups` |

`threes-once` asks that the answers to earlier questions are in the ledger. `nothing-twice` shows that for CA35S's client.

## 4. Closed cases

All hold by `refl`, without a client before them.

| Case | Outcome | Name |
| --- | --- | --- |
| A ring of four | 7, after 10 pairs and triples and one four | `ring` |
| The same without a budget for fours | 7 to 16, one four lacking | `too-small` |
| The same in six turns | The same as in one | `in-parts` |
| Limits that meet | Nothing is paid | `nothing-to-do` |
| An upper limit of 7 | The lower limit meets it, and the four isn't paid | `without-the-four` |
| Five equal singletons | 0 to 5, five named after five fours. The ten pairs tell all triples | `same-five` |
| A block apart from two others | Three triples are paid, and not ten | `skipped` |

**Refused:** the number without the four that it needs (`TooSmall`), and a start after a payment whose answer isn't in the ledger (`PaidTwice`). Each has a passing neighbour. **Ten faults planted in `Client.agda` are all refused.** `Controls` alone misses two of them, and `Once` refuses those.

## 5. Compared

The account knows the rows of each block. It checks the limits, that each question tells something new, that nothing is paid twice, the budgets, each four with its answer, and the five that are named. The three ways to group give the same replies.

| Families | Way | Number known | Five named | Mean width of the limits | Fours paid |
| --- | --- | --- | --- | --- | --- |
| 19,548 left open by CA35S (453 stand for them) | Client, all probes | 0 | 0 | 1.12 | 0 |
| | Then this step | 18,324 | 1,224 | 0.07 | 9,792 |
| | This step alone | 18,324 | 1,224 | 0.74 | 27,276 |
| 3,000 held out | Client | 1,618 | 0 | 1.34 | 0 |
| | Client, all probes | 1,618 | 0 | 1.34 | 0 |
| | Then this step | 2,094 | 906 | 0.94 | 17,324 |
| | This step alone | 1,458 | 1,542 | 20.99 | 27,098 |

The held-out families are new and random: 5 to 9 blocks on 3 to 5 bits, some with hidden names. In each of them some four share a tuple. CA35S's probes help with none of them.

**The client should come first.** Alone, this step knows 636 numbers fewer and has far wider limits where five share a tuple.

With budgets of 0 to 3 in up to three turns all checks hold too. Direct counts gave each number for the families where they were asked for: all 453, and 2,497 of the 3,000.

## 6. Counted and timed

A whole process that answers the same request five times: the median of seven rounds in mixed order after a warm-up. Many ranges overlap. Starting takes 1 ms.

| Request | Blocks | Client, ms | Then this step, ms | Step alone, ms | Direct, nothing empty, ms | Fours paid | Outcome of the step |
| --- | --- | --- | --- | --- | --- | --- | --- |
| The client's limits meet | 24 | 5.7 | 7.3 | 4.8 | 11 | 0 | The number |
| One ring | 4 | 4.8 | 4.5 | 4.8 | 5.1 | 1 | 7, before 7 to 8 |
| 4 rings | 16 | 19 | 23 | 12 | 14 | 4 | 28, before 28 to 32 |
| 12 rings | 48 | 210 | 232 | 80 | 56 | 12 | 84, before 84 to 96 |
| 12 fives in which four share | 60 | 440 | 475 | 117 | 88 | 0 | 96, before 84 to 96 |
| 16 fours with a common triple | 19 | 44 | 60 | 26 | 31 | 16 | 112, before 112 to 128 |
| The same, long hidden names | 19 | 1,317 | 1,279 | 1,286 | 4,508 | 16 | The same |
| 7 blocks that all share | 7 | 17 | 30 | 22 | 255 | 35 | 112 to 176, five named |
| 9 blocks that all share | 9 | 45 | 86 | 59 | 12,958 | 126 | 448 to 832, five named |

- **Where the limits meet the step costs nothing.** It makes no solve, and the allocation is the same to 0.01 MB.
- **Where it finds the number it adds 2 to 17%** of allocation to the client's, and 22% for a single ring.
- **Groups help with long hidden names.** Fresh joins allocate 7,257 MB there, and groups 6,011. Of the 1,390 MB that fresh joins add to the client, groups save 1,247. Elsewhere the ways can't be told apart by time.
- **The client is the expensive part for many blocks.** For 12 rings it allocates 351 MB, and this step alone 130. The step alone loses numbers, as section 5 shows.
- **Counting each choice** took 8.6 s for nine blocks. In a trial it was stopped at 30 s for 4 rings, and both direct counts were for 11 blocks that all share something. So these aren't in the table.
- **Live data** stays under 2.5 MB for all ways but the direct counts, which hold up to 120 MB.

[`recorded.txt`](../../agda/ca36r/recorded.txt) has the counts, [`times.txt`](../../agda/ca36r/times.txt) the ranges and the other ways, and [`raw.csv`](../../agda/ca36r/raw.csv) the samples.

## 7. Limits

- Five that share a tuple are only found after all fours are paid. A cheaper sign for them wasn't looked for.
- The direct count without empty choices is a comparison only. It is compared with the account, not proved.
- The held-out families are random. How often users' unions look like them isn't known.
- `run.py` is run by hand. CI checks the modules and the two refused files.

**Proposal, not adopted:** a direct count that skips empty intersections, with a budget and a proof. It would be the better last step for blocks that share little, and it also gives a number where five share a tuple, if its budget suffices.

## 8. Commands

| Command, in `agda/` | Result |
| --- | --- |
| `bash caf2/run.sh roots $(cat ca36r/roots.txt)` | Accepted |
| `python3 -B caf3/gate.py inventory --base a0f7454e…` | Accepted |
| `nix-shell toolchain.nix --run 'python3 ca36r/run.py check'` | The recorded text. Building takes a few minutes, the comparison about two |
| `nix-shell toolchain.nix --run 'python3 ca36r/run.py measure 7 raw.csv'` | `times.txt` |
| `mypy --strict ca36r/run.py` | No issues |
