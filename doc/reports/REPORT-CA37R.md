# Report: step CA37R (the last part of a count, with fewer futile fours and a direct count)

1 January 2027 · Claude for Timothy Barbour · Brief: CA37R in `doc/TASK-AGDA-CA37.md` (PR 1637) · Builds on [CA36R](REPORT-CA36R.md), [CA37E](REPORT-CA37E.md), [CA37F](REPORT-CA37F.md) and [CA37G](REPORT-CA37G.md) · Trace [`doc/trace/CA37R.md`](../trace/CA37R.md) · Base `464081702d59badc3065e2cc0e5b19bd8c7f4da6` · Sources [`agda/clients/CA37R/`](../../agda/clients/CA37R), [`agda/test/refused/CA37R/`](../../agda/test/refused/CA37R), [`agda/ca37r/`](../../agda/ca37r)

## 1. Answer

**All 1,114 open held-out families now get their number.** CA36R's sum with fours gives it for 208 of them.

**The joined client solves a quarter less than all fours followed by a direct count:** 54,921 fours and direct solves instead of 73,531. It skips 15,135 of the 17,324 fours, because CA37F's look finds five blocks that share a tuple.

**But it isn't the fastest way.** For 200 of these families it takes 739 ms. Without any fours it is 646 ms, and CA37G's direct count with nothing before it takes 157 ms. Most of the time goes into the sum: its pairs, triples and tests.

**So I don't propose the joined client for use.** The useful results are the theorems: direct counting may take over after any sound ledger, region by region, with a budget of its own, and it always ends with the number if the budget is enough.

**What to try next:** count directly from the start, or straight after a very short ordinary client. The one input here where that loses is 24 blocks in 16 regions, 17 ms against 6 ms.

## 2. The client

`Client.Resolve.turn` has three budgets: for pairs and triples, for fours, and for direct solves.

1. Pairs and triples that the sum lacks are paid, as in CA36R.
2. When only fours are lacking, CA37F's look with two blocks as anchor comes first. If it finds five that share tuples, no four is paid. The number that they certainly share is added to the lower limit.
3. Otherwise fours are paid, as in CA36R.
4. If five were found, or CA36E's verdict names five, the rest is counted directly. This change is final, and later turns go on with it.

**The direct count works on each region by itself.** A region whose limits meet is closed at once. What one region leaves of the budget goes to the next. Each region begins with limits from the ledger, and with what the other regions leave of the limits for the whole.

**A five that is only named adds nothing.** It decides only that fours can't help, and the direct count doesn't rely on it.

## 3. What is proved

For all blocks, all sound ledgers and safe limits.

| Statement | Name |
| --- | --- |
| The number is between the limits after any budgets, in any number of turns | `Right.safe`; for direct counting alone `PartsRight.direct-safe` |
| The limits are never wider than before | `Right.within` |
| With enough for the open regions, both limits are the number, whatever was paid before | `Right.enough-ends`, `PartsRight.direct-ends` |
| At the change it is enough to have one solve for each choice of two or more blocks of a region | `Right.change-ends`, `PartsRight.needed-at-first` |
| Direct counting pays no more than its budgets, and nothing if the limits meet | `Right.no-more-than`, `PartsRight.nothing-if-met` |
| Five different blocks, in any order, make the sum with fours too small by all that they share | `Excess.five-below` |
| So what CA37F certifies may be added to the lower limit, whatever fours are lacking | `Excess.with-excess-right`, `Right.excess-safe` |
| If five are found, no four is paid in that turn | `Right.no-four-then` |
| After the change the ledger and the fours stay as they are | `Right.stays` |
| The sizes of the regions add up to the union | `Apart.adds-up` |

**Not proved:** that no choice of blocks is counted twice within a region (the model checks it), and that the fours skipped could never have given a number (CA37F compares it).

## 4. Closed cases

Nothing counts before the client here. [`Controls.agda`](../../agda/clients/CA37R/Controls.agda), and family 311 in a file of its own.

| Blocks | Five found | Fours | Limits before direct counting | Direct solves | Number |
| --- | --- | --- | --- | --- | --- |
| The chain, all five share one tuple | No, only named | 5 | 15 to 24 | 26 | 16 |
| The chain, they share nothing | No, only named | 5 | 15 to 24 | 26 | 15 |
| Family 311, the named five share nothing | No, only named | 9 | 32 to 47 | 63 | 32 |
| One tuple five times | Yes | 0 | 1 to 1 | 0 | 1 |
| Five blocks that share 000, seen by two | Yes | 0 | 8 to 9 | 11 | 8 |
| The same kind, not seen by two | No, only named | 5 | 7 to 12 | 20 | 8 |

- **The chain pair** looks the same in every count up to the fours. Only the direct count tells them apart.
- **The excess can be enough by itself:** for one tuple five times the limit is 5 − 10 + 10 − 5 + 1 = 1.
- **Smallest negative control:** one more tuple for the named five of the second chain gives a lower limit of 16, and the union has 15 (`not-for-named`).
- **One solve too few** leaves 15 to 20 for the first chain. Another turn needs one solve (`one-too-few`).
- **Two regions:** a budget of 15 finishes the first and begins the second. Two turns pay 22, as one does (`one-after-the-other`).

**Refused,** each with a passing neighbour: a tuple added for a five that is only named (`NamedAdds`), fours paid although five are found (`FoursAfterAll`), and limits that meet one solve too early (`TooEarly`).

## 5. Compared

[`run.py`](../../agda/ca37r/run.py) has an account from the rows of each block, and follows each region with CA37G's model. For each family, way and budget the limits, the solves and the empty ones are the model's. Only the limits at the beginning of a region come from the reply, and the account checks that they are safe.

The open families are those where the client has ended, all needed pairs and triples are paid, and only fours are lacking.

| 1,114 held-out families | Number known | Fours | Direct solves | Together |
| --- | --- | --- | --- | --- |
| The sum with fours (CA36R) | 208 | 17,324 | | 17,324 |
| All fours, then region by region | 1,114 | 17,324 | 56,207 | 73,531 |
| No fours, region by region | 1,114 | 0 | 63,542 | 63,542 |
| This client without the excess | 1,114 | 2,189 | 56,207 | 58,396 |
| **This client** | 1,114 | 2,189 | 52,732 | **54,921** |

| Five blocks on three bits, 3,360 weighted cases | Number known | Fours | Direct solves | Together |
| --- | --- | --- | --- | --- |
| The sum with fours (CA36R) | 2,136 | 9,792 | | 9,792 |
| All fours, then region by region | 3,360 | 9,792 | 17,784 | 27,576 |
| No fours, region by region | 3,360 | 0 | 49,704 | 49,704 |
| **This client** | 3,360 | 4,872 | 10,344 | **15,216** |

- **The excess** settles 87 held-out families without a direct solve, and 528 cases on three bits.
- **Small direct budgets help little.** With 5 or 10 solves the joined client knows 295 held-out numbers, with 20 it is 307, and with 40 it is 459. The mean width falls from 2.48 to 2.14. Without the sum 40 solves give 360 numbers and a width of 2.49.
- **Regions hardly matter here.** All blocks together need 63,595 direct solves, and 63,542 by region. For 12 rings it is 1,188 against 132.
- **The direct count repeats much of the sum's work.** Of its 52,732 solves, 18,703 pairs and 15,424 triples were paid by the sum. The ledger keeps their numbers, but the direct count needs the joint blocks.
- **Another 11,098 solves could be skipped at once:** they find nothing, and the sum's pairs and triples tell it already.
- **Turns:** 600 families with several turns agree with the model, and 600 with small budgets of all three kinds go on where they stopped. Nothing is counted twice by the direct count, in one turn or several.

## 6. Times

A whole process that answers a request five times, or 200 families once: the median of seven rounds in mixed order after a warm-up. Starting takes 1 ms. All ways give the number.

| Request | This client, ms | All fours, then direct | No fours | No sum, by region | No sum, all together |
| --- | --- | --- | --- | --- | --- |
| The chain, sharing one | 8.1 | 7.7 | 6.7 | 6.2 | 3.4 |
| Family 311 | 25 | 23 | 21 | 17 | 7.0 |
| 24 blocks in 16 regions | 6.2 | 7.8 | 8.0 | 8.1 | 17 |
| 12 rings | 347 | 276 | 281 | 268 | 79 |
| 12 fives in which four share | 534 | 563 | 549 | 527 | 91 |
| 16 fours with a common triple | 69 | 61 | 78 | 65 | 23 |
| The same with long hidden names | 1,393 | 1,344 | 1,336 | 1,266 | 117 |
| 9 blocks that all share | 231 | 218 | 180 | 171 | 134 |
| 11 blocks that all share | 1,021 | 1,028 | 916 | 889 | 775 |
| 200 open held-out families | 739 | 813 | 646 | 454 | 157 |

- "No sum, by region" is the ordinary client without probes, and then its regions. "All together" has nothing before it.
- **For the held-out families the joined client is 9% faster than all fours first, and 14% slower than no fours.** The look and the sum's test for fives cost more than the direct solves that they save.
- **Live data** is never above 12 MB. That is for 11 blocks that all share, in all ways.

[`recorded.txt`](../../agda/ca37r/recorded.txt) has the counts, [`times.txt`](../../agda/ca37r/times.txt) the ranges and allocation, and [`raw.csv`](../../agda/ca37r/raw.csv) the samples.

## 7. Limits, and what follows

- The families are random. How often users' unions look like them isn't known.
- These are families that the ordinary client leaves open. Whether direct counting from the start is also better for those that the client settles isn't measured here, and the input with 16 regions shows that it can be worse.
- Solves can still double with each further block that shares tuples. A budget is needed in any case.
- **Proposal:** an offer by name that counts directly after a small ordinary budget. `direct-safe` and `direct-ends` cover it already. It needs a measurement over all held-out families, not only the open ones.
- **If the sum stays,** it should hand over its joint blocks, or at least let the direct count skip what it knows to be empty.

`run.py` is run by hand. CI checks the modules and the three refused files.

## 8. Commands

| Command, in `agda/` | Result |
| --- | --- |
| `bash caf2/run.sh roots $(cat ca37r/roots.txt)` | Accepted |
| `python3 -B caf3/gate.py inventory --base 46408170…` | Accepted |
| `nix-shell toolchain.nix --run 'python3 ca37r/run.py check'` | The recorded text. Most of the time goes into building |
| `nix-shell toolchain.nix --run 'python3 ca37r/run.py measure 7 raw.csv'` | `times.txt` |
| `mypy --strict ca37r/run.py` | No issues |

Twelve planted faults, each in a copy, are refused by Agda.
