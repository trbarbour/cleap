# Report: step CA37D (each region asks its own probes)

31 December 2026 · Claude for Timothy Barbour · Brief: CA37D in `doc/TASK-AGDA-CA37.md` (PR 1637) · Builds on [CA36D](REPORT-CA36D.md) and [CA35S](REPORT-CA35S.md) · Trace [`doc/trace/CA37D.md`](../trace/CA37D.md) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` · Sources [`agda/clients/CA37D/`](../../agda/clients/CA37D), [`agda/test/refused/CA37D/`](../../agda/test/refused/CA37D), [`agda/ca37d/`](../../agda/ca37d)

## 1. Answer

**One blocked region no longer stops the others.** With twelve regions that need one probe each, and a thirteenth in which four blocks share too much:

| | Probes | How far the limits are apart |
| --- | --- | --- |
| Before the first probe | 0 | 13 (91 to 104) |
| CA36D: one certificate for all | 2, then it stops | 13 |
| **Each region asks for itself** | 14 | **1** (103 to 104) |

There is still one budget and one ledger for all. It is proved that nothing is paid twice, also when regions split in between, and that the limits always hold the number.

**Which region should be next? After the client's own rounds, the smallest one first.** Halfway through twelve regions that need one to three probes, the limits are 8 apart, and 12 in a fair rotation or with one certificate for all. All three end at the number after 24 probes. **If the client asks nothing itself, the rotation is better:** 103 and not 140 apart after 40 solves.

**It costs time only where it goes on longer.** For the same probes it takes 3 to 7% more time.

## 2. How it works

| Step | What happens |
| --- | --- |
| 1 | CA35S's client spends its credit as before. Then the probes begin, until the budget is used up |
| 2 | Before each probe the regions are read from the ledger, as in CA36D. With one region, CA35S's certificate for the whole ledger decides, and nothing changes |
| 3 | With more regions each one has a rank: what it has paid (*rotation*), or its size (*the smallest first*). Of equal ranks the earlier region goes first |
| 4 | CA35S's certificate is asked for the first region, with that region's part of the ledger. A region is *done* if its limits meet or if four blocks are named. Then the next one is asked |
| 5 | The question is paid in the ledger of the whole family, and booked to a member of the region |

**A payment is booked to a member, not to a region.** So a split needs no rule for sharing: what a region has paid is the sum over its members, and each part takes along its own. Regions are never kept. They are read anew before each probe.

Each region also has a place in its list of questions, so that it doesn't read what it has read. After a split the parts start anew. That costs readings from memory, but no solve.

## 3. What is proved

For any policy, credit, budget and parts of the credit:

| Statement | Name |
| --- | --- |
| **No two paid questions have the same members,** whoever asked and whatever the regions were then | `no-repeat`, `blocks-pay-once` |
| **The limits by region hold the number of the union** | `around-parts`, `union-between` |
| A question is worth a solve in a region's ledger exactly if it is in the whole one | `worth-same` |
| Credit in parts gives the same state. Without a budget it is CA33F's client, and with one it is never wider | `any-parts`, `original`, `not-wider` |
| **What the regions have paid adds up to the number of probes,** for the regions as they are then | `regions-paid`, `nothing-lost` |
| **A region that is cut passes on just what it has paid** | `passed-on` |
| The region that asks has paid one more, and no other one has | `whose-turn`, `the-payer` |
| **In a rotation no region gets more than one probe ahead of one that isn't done** | `one-ahead` |
| **If credit is left,** the number is known, or the budget is used up, or each region is done | `when-left` |
| **Then a region in which of any four blocks three share nothing has its number, whatever the other regions are.** If all are so, the number of the union is known | `each-on-its-own`, `all-covered` |

All but the statements about blocks hold for any members that each show finitely many things.

## 4. Controls

All hold by `refl`.

| Case | Result | Name |
| --- | --- | --- |
| **Ten blocks in two regions, one of them blocked:** CA36D | 14 to 16 after 2 probes | `stopped-early` |
| The same, each region for itself | 15 to 16 after 3. One region paid 1, the blocked one 2 | `region-by-region`, `two-places` |
| **Four blocks on two sides.** After four solves one pair between the sides is unknown | One region, which has paid 4 | `before-the-split` |
| **The fifth solve finds it empty** | Two regions. One has paid 1, the other one 4 | `at-the-split` |
| In the end | 24, after 6 solves. They paid 1 and 5 | `in-the-end` |
| The two orders for the same regions, and equal ranks | The other way round, and the first one stays first | `both-orders`, `stays-first` |
| The places that are kept | Found again; a part starts anew, and the old place goes away | `both-kept`, `part-starts-anew`, `old-goes-away` |

**Refused:** a number for the blocked region (`BlockedStaysOpen`), a split at which both parts take the whole payment (`NotPaidByEach`), and a region with a member twice (`TwicePlaced`). Each has a passing neighbour.

**Twenty-eight faults were planted in the code that computes.** Proofs refused twenty and closed cases seven. Six of those seven, about the places, were found only after `two-places` and the last row of the table had been added. The last fault changes nothing: it resets the place for the whole ledger when a region asks, and that place isn't read again, since regions never join.

## 5. Compared with an account from the rows

[`run.py`](../../agda/ca37d/run.py) keeps its own account of what was paid and works out the regions from the rows of the blocks. For each request it plays the probes back. Each one has to belong to the region that the policy names, and to be new. The booked payments have to add up for each region. All agreed.

| Families, enough credit and probes | | The number is known | Solves | Probes | A split between two probes | Both parts had paid |
| --- | --- | --- | --- | --- | --- | --- |
| **2,869,685 with five blocks on three bits** | CA36D and both orders | 2,852,165 | 20,669,760 | 7,632 | 0 | 0 |
|  | Regions alone, both orders | 2,706,809 | 22,490,457 | all | 706,678 | 322,468 and 322,180 |
| 8,197 others with up to six blocks | CA36D and both orders | 7,867 | 35,737 | 24 | 0 | 0 |
|  | Regions alone, both orders | 7,540 | 34,962 | all | 337 | 165 |
| **1,500 with two sides of two to five blocks** | CA36D | 1,404 | 24,869 | 15 | 0 | 0 |
|  | Both orders | **1,407** | 24,871 | 17 | 0 | 0 |
|  | Regions alone, in rotation | 1,214 | 24,116 | all | 612 | 503 |

- **On small families there is nearly nothing to gain,** since the client leaves few questions open. The three more numbers cost two probes.
- **After the client's rounds a split never comes between two probes.** By then all pairs are solved. So splits were tried with *regions alone*, where the client asks nothing itself.
- **The regions alone are no replacement for the client.** They find fewer numbers, since the certificate gives up at the first four blocks that share too much.
- The same families with credit and budget cut at random, at once and in parts, agreed too.

The 66,372 families of five that are run stand for all, as in CA35S, and the table counts what they stand for. Eight malformed requests were refused.

## 6. What each probe tells

How far the limits by region are apart, with enough credit. Regions with *one to three probes* have five or six blocks, and those with one probe have five.

| Regions | | 0 probes | 4 | 8 | 12 | 16 | 20 | The end |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| **One probe each, and one blocked** | CA36D | 13 |  |  |  |  |  | 13 after 2 |
|  | Rotation | 13 | 9 | 5 | 1 |  |  | 1 after 14 |
|  | Smallest first | 13 | 9 | 5 | 1 |  |  | 1 after 14 |
| **One to three probes each** | CA36D | 16 | 16 | 16 | 12 | 8 | 4 | 0 after 24 |
|  | Rotation | 16 | 15 | 14 | 12 | 10 | 8 | 0 after 24 |
|  | Smallest first | 16 | 14 | 11 | 8 | 6 | 4 | 0 after 24 |
| The same, and one blocked | CA36D | 17 | 17 | 17 |  |  |  | 17 after 10 |
|  | Rotation | 17 | 16 | 15 | 13 | 12 | 10 | 1 after 26 |
|  | Smallest first | 17 | 15 | 12 | 9 | 9 | 5 | 1 after 26 |
| One to three, and a bridge | CA36D | 16 | 16 | 16 |  |  |  | 16 after 9 |
|  | Rotation | 16 | 15 | 14 | 13 | 11 | 8 | 2 after 23 |
|  | Smallest first | 16 | 14 | 11 | 8 | 6 | 4 | 2 after 23 |
| One to three, and a late bridge | CA36D | 16 |  |  |  |  |  | 16 after 0 |
|  | Rotation | 16 | 15 | 14 | 13 | 11 | 7 | 1 after 23 |
|  | Smallest first | 16 | 14 | 11 | 9 | 7 | 3 | 1 after 23 |

- **CA36D's certificate tells nothing for nine probes here.** It goes through the pairs and triples of all regions in one order, and with a blocked region it stops before any region is settled.
- **The smallest first is ahead of the rotation by up to six in the middle, and never behind it** in these families. It is behind CA36D once, by one.
- **A bridge between two regions stays open** in all ways: its region has four blocks that share too much. Only the others are settled.
- **The late bridge** lies in one region, but no single bit says so. The client's rounds find that out before the first probe. In that region four blocks share too much, so it stays 1 apart.

**If the regions ask alone,** each solve is a probe, and the picture is another one:

| After so many solves | | 0 | 40 | 80 | 120 | 160 | 200 | The end |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| One probe each | Rotation | 168 | 116 | 64 | 48 | 32 |  | 0 after 192 |
|  | Smallest first | 168 | 131 | 98 | 61 | 28 |  | 0 after 192 |
| The same, and one blocked | Rotation | 182 | 129 | 78 | 61 | 39 | 12 | 2 after 205 |
|  | Smallest first | 182 | 145 | 112 | 75 | 42 | 4 | 2 after 205 |
| One to three probes each | Rotation | 176 | 103 | 75 | 52 | 41 | 16 | 0 after 224 |
|  | Smallest first | 176 | 140 | 108 | 73 | 40 | 18 | 0 after 224 |

The rotation is ahead for the first half. The first questions of a region tell most. At the end the smallest first can be ahead.

## 7. Counted and measured

With enough credit and probes. Times are medians of seven interleaved rounds after a warm-up, for the whole process with reading and printing. Starting and stopping takes 0.6 ms.

| Request | | By region | Solves | Probes | Cells looked up | ms (range) |
| --- | --- | --- | --- | --- | --- | --- |
| **Twelve regions, one probe each** | CA36D | 96 | 192 | 12 | 435,401 | 265 (262 to 272) |
|  | Rotation | 96 | 192 | 12 | 482,327 | 274 (271 to 281) |
|  | Smallest first | 96 | 192 | 12 | 518,561 | 278 (275 to 284) |
|  | Alone, rotation | 96 | 192 | 192 | 3,459,064 | 1,306 (1,292 to 1,541) |
|  | Alone, smallest first | 96 | 192 | 192 | 3,622,084 | 1,110 (1,104 to 1,316) |
| **The same, and one blocked** | CA36D | 91 to 104 | 194 | 2 | 235,226 | 148 (146 to 163) |
|  | Rotation | 103 to 104 | 206 | 14 | 638,737 | 393 (388 to 422) |
|  | Smallest first | 103 to 104 | 206 | 14 | 681,559 | 395 (389 to 430) |
| **One to three probes each** | CA36D | 96 | 224 | 24 | 836,085 | 553 (544 to 592) |
|  | Rotation | 96 | 224 | 24 | 960,599 | 585 (582 to 830) |
|  | Smallest first | 96 | 224 | 24 | 1,028,075 | 591 (589 to 611) |
|  | Alone, rotation | 96 | 224 | 224 | 4,700,278 | 1,875 (1,859 to 1,939) |
|  | Alone, smallest first | 96 | 224 | 224 | 4,571,862 | 1,649 (1,628 to 1,683) |
| The same, and one blocked | CA36D | 87 to 104 | 222 | 10 | 534,883 | 383 (373 to 388) |
|  | Rotation | 103 to 104 | 238 | 26 | 1,189,030 | 789 (779 to 809) |
|  | Smallest first | 103 to 104 | 238 | 26 | 1,269,846 | 800 (786 to 809) |
| One to three, and a bridge | CA36D | 80 to 96 | 221 | 9 | 450,500 | 301 (298 to 316) |
|  | Rotation | 94 to 96 | 235 | 23 | 964,970 | 611 (597 to 621) |
|  | Smallest first | 94 to 96 | 235 | 23 | 1,023,851 | 611 (603 to 625) |
| One to three, and a late bridge | CA36D | 80 to 96 | 211 | 0 | 189,028 | 121 (117 to 123) |
|  | Rotation | 95 to 96 | 234 | 23 | 971,877 | 619 (605 to 903) |
|  | Smallest first | 95 to 96 | 234 | 23 | 1,021,034 | 613 (599 to 622) |
| One large region: 40 planes | CA36D | 4078 | 2899 | 0 | 1,646,782 | 695 (686 to 702) |
|  | Rotation | 4078 | 2899 | 0 | 1,647,068 | 696 (687 to 703) |

- **Where all ways end at the number with the same probes, asking by region takes 3 to 7% more time** and 11 to 23% more cells. The cells are for the regions, which are read again before each probe.
- **Where CA36D stops early, the time grows with the probes.** With one region blocked it is 393 and not 148 ms, for 14 probes and not 2.
- **The two orders cost the same,** within the noise. The smallest first copies more triples into the regions' ledgers, since it asks the same region several times.
- **One large region costs nothing more:** 286 cells.
- **Regions alone take 2.8 to 4.8 times as long,** since the regions are read before each solve.
- **Memory:** 2.9 MB of live data at most, and the same for all ways within 0.03 MB. This is from one more run with `+RTS -G1 -A64k -F0.1`, which collects all the time and so also near the end.

The cells are GHC's own counts, from a separate program. All counts are in [`recorded.txt`](../../agda/ca37d/recorded.txt), all medians, ranges and allocations in [`times.txt`](../../agda/ca37d/times.txt), and the samples in [`raw.csv`](../../agda/ca37d/raw.csv). They also have the runs with 8 probes. No run was stopped or left out.

## 8. Limits

- **The size isn't the work that is left.** The smallest first is a guess. Here small regions also need fewer probes.
- **A region is done at the first four blocks that share too much,** even if other questions in it could still narrow its limits. That is CA35S's rule.
- **A later reading can be wider than an earlier one,** as CA36D found. The result is cut with the client's limits, but not with earlier results. So a caller who looks several times has to keep the narrowest.
- **Each probe reads all regions again.** CA36S's kept parts would save most of that.
- **Fairness is proved for one step at a time,** for the regions as they are at that step. After a split the parts may be behind or ahead by what they had paid.

## 9. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the seven modules and the three refused files | Accepted, and refused with the messages they state |
| `run.py`: `compared`, `told`, `counted`, `measured` with 7 rounds, on two builds of the driver | As in sections 5 to 7. By hand, not in CI |
| `mypy --strict agda/ca37d/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca37d/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base d9903a84…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 to 7 only:** the reader of requests, Agda's compiler, GHC and the Python account. No postulate, hole, primitive or builtin binding, and no unresolved assumption.

## 10. Recommendation

1. **Use probes by region where CA36D reads limits by region.** It is never wider than the client without probes, and a blocked region doesn't stop the others.
2. **After the client's rounds, take the smallest region first.** Take the rotation if every region has to advance, or if nothing has been asked yet.
3. **Keep the client's rounds.** Regions alone solve about as much and learn less.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
