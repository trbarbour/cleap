# Report: step CA36D (disjoint regions settled on their own)

30 December 2026 · Claude for Timothy Barbour · Brief: CA36D in `doc/TASK-AGDA-CA36.md` (PR 1571) · Builds on [CA35S](REPORT-CA35S.md) and CA34H · Trace [`doc/trace/CA36D.md`](../trace/CA36D.md) · Base `001d878051e87f7514eb0b44309bd2989dde4260` · Sources [`agda/clients/CA36D/`](../../agda/clients/CA36D), [`agda/test/refused/CA36D/`](../../agda/test/refused/CA36D), [`agda/ca36d/`](../../agda/ca36d)

## 1. Answer

**Eight probes now tell something about twelve regions: 92 to 96, and not 84 to 96.** This is what the brief aimed for.

| Probes for twelve regions that need one each | 0 | 8 | 12 |
| --- | --- | --- | --- |
| CA35S's limits | 84 to 96 | 84 to 96 | 96 |
| Limits by region | 84 to 96 | **92 to 96** | 96 |
| Further solves | 0 | 0 | 0 |
| Cells looked up | 5.2% more | 2.4% more | the same |

A *region* is a set of blocks that hang together by pairs that aren't known to be empty. Two regions share no tuple, so their limits add up. The sum is cut with CA35S's own limits. **So the result is never wider than before, and it needs no solve.**

**This helps when the credit or the budget runs out, and seldom otherwise.** Among all 2,869,685 families of five blocks on three bits it gives nothing new once the credit is enough. When the credit is cut at random, 88,084 of them get narrower limits.

**An open region still stops the probes for the others.** CA35S's probes end as soon as four blocks are named that share too much. With a thirteenth region of that kind they end after two, and the limits stay at 91 to 104.

## 2. How it works

| Step | What happens |
| --- | --- |
| 1 | CA35S's client spends its credit and its budget as before |
| 2 | If its limits meet, they are the result. The regions aren't read |
| 3 | Otherwise two blocks are *apart* if the ledger says that they share nothing. What isn't apart is connected, also if nobody has asked yet |
| 4 | With one region only, CA35S's limits are the result |
| 5 | Each region gets a ledger of its own: its pairs, and its solved triples under new names. CA35S's limits are read from that |
| 6 | The sums of the lower and of the upper limits are cut with CA35S's limits |

`each-region` lists the regions with their own limits, for a caller who wants to know which ones are still open.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **Each block is in exactly one region, exactly once.** The same block twice is two members | `exactly-once` |
| **Any two members of two regions are apart by the ledger.** So a pair that nobody has solved never lies between two regions | `separate` |
| The ledger of a region is right if the whole one is | `part-sound` |
| **The sum of the regions' limits holds the number of the union,** for each right ledger | `regions-right` |
| **So do the limits of the client in the end,** for any credit, any parts of it and any budget | `number-between`, `union-between` |
| They are never wider than CA35S's | `never-wider` |
| Credit in parts gives the same state, and the limits are read from the state alone | `in-any-parts` |

All statements but `union-between` hold for any members that each show finitely many things.

## 4. Controls

All hold by `refl`.

| Case | Result | Name |
| --- | --- | --- |
| **Four blocks on two sides, after one solve.** Three of the four pairs between the sides are known to be empty, and one is unknown | One region, 12 to 24 | `one-unknown` |
| **After the next solve,** which finds that pair empty | Two regions, 16 to 24. CA35S has 12 to 24 | `then-empty` |
| The same with enough credit | 22, from the client alone | `in-the-end` |
| The credit in parts, one of them empty | The same | `in-parts` |
| A region's ledger, where one solved triple has a member outside | That triple is dropped, the other one gets its new name | `for-the-region` |
| **Eight blocks. Four on one side share too much** | 28 to 30, and not 26 to 30 | `open-on-one-side` |
| **Eight blocks, all questions answered. Each side is settled alone** | 26, and not 24 to 26 | `known-by-region` |

**Refused:** two regions while the pair is unknown (`UnknownPair`), a settled sum while one region is open (`OneOpen`), and a triple with a member outside in the region's ledger (`OutsideDropped`). Each has a passing neighbour.

**Twenty-one faults were planted in the code that computes.** Twenty were refused by proofs. The last one, where two members are never apart from an empty list, was refused by a closed case.

## 5. Compared with an account from the rows

[`run.py`](../../agda/ca36d/run.py) works out the regions again, from the rows of the blocks and the questions that were paid. For each region it checks that its limits hold the number of its own blocks. It also checks that the result is exactly the sum cut with the client's limits, and that credit in parts changes nothing. All agreed. The program runs 66,372 families of five that stand for all of them, as in CA35S, and the table counts what they stand for.

| Families | Credit | Narrower by region | The number is known: CA35S | By region |
| --- | --- | --- | --- | --- |
| **2,869,685 with five blocks on three bits** | Enough, with probes | 0 | 2,850,137 | 2,850,137 |
|  | Cut at random | 88,084 | 1,828,325 | 1,836,061 |
|  | Cut, and the client looks after each solve | 9,542 | 1,867,633 | 1,867,633 |
| 8,197 others with up to six blocks | Enough, with probes | 0 | 7,864 | 7,864 |
|  | Cut at random | 197 | 5,785 | 5,792 |
|  | Cut, a look after each solve | 2 | 5,825 | 5,825 |
| **1,500 with two sides of two to five blocks** | Enough, no probes | 6 | 1,402 | 1,408 |
|  | Enough, with probes | 5 | 1,411 | 1,416 |
|  | Cut at random | 123 | 1,027 | 1,035 |
|  | Cut, a look after each solve | 9 | 1,031 | 1,036 |

- **Much of the gain with a cut credit comes from reading the ledger again.** The client looks at its limits only between its rounds, and the regions are read from the newest ledger. The rows with a look after each solve show what the regions give by themselves.
- **The sum alone can be wider than CA35S's limits** (4,734 of the families of five, in the third row). So the cut is needed.
- **The limits by region can get wider again when more is known,** in 2,112 of these families with their credit in parts. Both results are right. CA31R's client keeps its best limits, and this reading keeps nothing. A caller who looks several times should keep the narrowest.

## 6. Counted and measured

The credit is enough for all pairs and triples, except in the last row. Times are medians of seven interleaved rounds after a warm-up, for the whole process with reading and printing. Starting and stopping takes 0.8 ms.

| Request | Probes | Limits: CA35S | By region | Solves | Cells: CA35S | By region | ms: CA35S (range) | By region (range) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| **Twelve regions, one probe for each** | 0 | 84 to 96 | 84 to 96 | 180 | 136,439 | 143,501 | 150 (142 to 153) | 149 (143 to 164) |
|  | 8 | 84 to 96 | **92 to 96** | 188 | 334,039 | 341,925 | 356 (343 to 404) | 360 (338 to 417) |
|  | 12 | 96 | 96 | 192 | 435,401 | 435,401 | 461 (435 to 522) | 508 (453 to 740) |
| The same twelve, and a block in two of them | 0 | 86 to 96 | 86 to 96 | 192 | 144,051 | 150,891 | 166 (155 to 241) | 167 (156 to 184) |
| The same twelve, and one more in which four share too much | 2 | 91 to 104 | 91 to 104 | 194 | 227,605 | 235,226 | 251 (245 to 267) | 263 (253 to 316) |
| **One large region, settled by the client:** 40 planes | 0 | 4,078 | 4,078 | 2,899 | 1,530,445 | 1,530,445 | 1,064 (1,034 to 1,454) | 1,049 (1,027 to 1,097) |
| **The same, still open, with credit 300** | 0 | 3,376 to 7,520 | 3,376 to 7,520 | 300 | 160,172 | 160,458 | 61.6 (58.6 to 62.9) | 61.6 (60.0 to 67.7) |

- **The time for the regions is lost in the noise.** At twelve probes both do the same work, cell by cell, and their medians still differ by a tenth. So no smaller difference in this table means anything.
- **The counts are what shows the cost:** 7,062 more cells at 0 probes and 7,886 at 8, all from memory. Allocation grows by 0.5% and 0.2%.
- **With one region the cost is the partition alone,** 286 cells for 40 open planes.
- **If the client's limits meet, nothing is read,** and the cells are the same.
- **Memory:** 2.0 MB at most for twelve regions both ways, 2.5 with the thirteenth, 0.9 for the planes. This is live data with a full collection about every 64 KB, so the end of the run is in the sample.

All counts are in [`recorded.txt`](../../agda/ca36d/recorded.txt), all medians in [`times.txt`](../../agda/ca36d/times.txt) and the samples in [`raw.csv`](../../agda/ca36d/raw.csv). No run was stopped or left out.

## 7. Limits

- **The regions are those that the ledger can tell.** Two groups that share nothing are one region until all pairs between them are known to be empty.
- **That a region can't be divided further** is checked by the account, not proved.
- **Each reading starts from nothing.** CA36S is to do this only for the region that a probe changes.
- **A trap for compiled Agda.** `Grown`, the result of one step of the partition, was a record at first. All proofs held, but the compiled program worked each step out once for each field. So the time doubled with each block, and twelve regions didn't end. As a data type it is matched once. Only the counts showed this.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the eight modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca36d/run.py record'`, and `measure 7 agda/ca36d/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca36d/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca36d/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 001d8780…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin. The two families with eight blocks are in a module that no other imports.

## 9. Recommendation

1. **Read the limits by region whenever CA35S ends with an interval.** It costs a few percent and no solve.
2. **Next, let each region ask its own probes,** so that one open region doesn't stop the others. That needs a new order of asking, not a new proof about limits.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
