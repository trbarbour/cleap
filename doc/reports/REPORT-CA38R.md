# Report: step CA38R (direct counting with the cap and without it)

2 January 2027 · Claude for Timothy Barbour · Brief: CA38R in `doc/TASK-AGDA-CA38.md` (PR 1701) · Builds on [CA38K](REPORT-CA38K.md), [CA38D](REPORT-CA38D.md), [CA38G](REPORT-CA38G.md) and [CA37R](REPORT-CA37R.md) · Trace [`doc/trace/CA38R.md`](../trace/CA38R.md) · Base `6217f9619b5ed1dc4bcb3e21aa653b3dcd9f1351` · Sources [`agda/clients/CA38R/`](../../agda/clients/CA38R), [`agda/test/refused/CA38R/`](../../agda/test/refused/CA38R), [`agda/ca38r/`](../../agda/ca38r)

## 1. Answer

**The smallest justified option is CA37G's direct count with one credit, and the upper limit cut to 2^*j* once before it begins.** Here *j* is the number of visible bits. That is one line more than what has landed.

**The cap is worth having for its limits, not for its speed.** If the credit runs out, the limits for the 3,000 held-out families are about a third as wide. With enough credit the cap saves 0.4% of the solves, and the times are the same.

| The 3,000 families, mean width of the limits at a credit of | 10 | 20 | 40 | 80 |
| --- | --- | --- | --- | --- |
| Direct at once | 29.91 | 23.25 | 12.31 | 2.80 |
| **… with the cap** | 9.25 | 7.29 | 3.93 | 0.91 |
| Client first, then direct by region | 11.70 | 6.46 | 1.58 | 0.86 |
| **… with the cap** | **4.95** | **2.86** | **1.07** | **0.57** |

**It never costs anything.** At the same credit it never needs one solve more. That is proved for both ways, also if several regions share the credit, which CA38D had left open.

**If good limits at a small credit are what counts, the client still goes first,** as CA38K found. It has the narrower limits with the cap as well. But it pays for many pairs and triples twice (section 6), and with many blocks a small credit doesn't keep it fast (section 7).

## 2. The two ways

CA38K measured several ways to come to a direct count, and two of them were best for something. These are compared, each with the cap and without it.

| Way | What it does | Best for |
| --- | --- | --- |
| `at-once` | CA37G's direct count of all blocks | The number itself |
| `client-first` | CA35S's client with the whole credit, and then direct counting region by region with what it leaves | Limits, if the credit is small |

One credit is for everything. Each solve of two blocks or more costs one of it, whoever asks. Without the cap the two are CA38K's own policies (`Right.as-before`). With it the upper limit is cut once, before direct counting begins. CA38D proves that a second cut has nothing to do.

## 3. What is proved

For all blocks with any hidden names, any hints and any credit.

| Statement | Name |
| --- | --- |
| The number is between the limits, with the cap and without it | `Right.safe` |
| With the cap the upper limit is at most 2^*j* | `Right.low-enough` |
| **No more is spent than the credit** | `Right.within` |
| Enough credit gives the number, and the cap doesn't change what is enough. For `at-once` that is 2ⁿ − n − 1 for n blocks | `Right.ends` |
| **At the same credit the cap never costs a solve** | `Right.cap-never-costs` |
| … and so for any better limits that are handed over, for any sound ledger | `Fewer.never-dearer` |
| For `at-once` the limits with the cap lie within those without it | `Handed.at-once-no-wider` |
| **No two direct solves are for the same blocks, in all regions together** | `Right.no-two-alike`, `Once.logs-unlike` |
| Each block is in exactly one region, for any ledger | `Once.in-one-region` |

**Why regions needed a proof of their own.** What one region saves goes to the next one, and that one can then pay more. `Fewer.one-region` has the reason why the sum is still no larger: what a region pays more is covered by what it has more.

**Unique payments.** CA38G proves them for one direct count, and its choices name places in that count. Two regions can have the same places. `Once` therefore says what a choice means for the blocks of the family, and that no block is in two regions.

**Not proved: that the limits after the client are never wider with the cap.** The argument for `at-once` fails with several regions, since one solve more can make a count's limits worse. `Controls.one-more` shows it for four blocks: 5 to 7 after eight solves, 4 to 6 after nine. In the comparison the cap never gave wider limits.

## 4. Closed cases

All hold by `refl`, in a module that no other one imports.

| Blocks | Way | Credit | Without the cap | With it | Name |
| --- | --- | --- | --- | --- | --- |
| Four in a ring: 7 of 8 rows | At once | 5 | 4 to 14 | 4 to 8 | `ring-at-once` |
| | At once | 11 | | 7, with 11 solves | `ring-at-once` |
| | Client first | 3 | 6 to 10 | 6 to 8 | `ring-client` |
| | Client first | 21 | | 7, with 10 and then 11 solves | `paid-again` |
| One bit: no condition, 1, and 0 | At once | 9 | 2, with 3 solves | 2, with none | `full-at-first` |
| | Client first | 9 | | 2, with 2 solves of the client | `client-pays` |

**Refused,** each with a passing neighbour: that what the client paid costs direct counting nothing (`PaidOnce`), that the cap tells 7 from 8 (`CapAlone`), and that one solve more keeps the lower limit (`MoreIsBetter`). Eighteen planted faults in the client were each refused by a proof.

## 5. Equal credit

[`run.py`](../../agda/ca38r/run.py) asks all four at five credits for 5,100 families: the 3,000 from before and CA38K's seven classes of 300. Each reply is checked against the rows of the blocks. All direct counting is followed by CA37G's model, solve by solve.

| The 3,000 | At once | With the cap | Client first | With the cap |
| --- | --- | --- | --- | --- |
| Numbers known at 10 | 94 | 110 | 212 | **313** |
| at 20 | 678 | 692 | 934 | **1,026** |
| at 40 | 1,806 | **1,816** | 1,716 | 1,779 |
| at 80 | 2,756 | **2,757** | 2,302 | 2,348 |
| Solves with enough credit | 121,711 | **121,266** | 156,267 | 152,286 |
| Families where the cap saves a solve | | 18 | | 73 |

| Mean width at credit 40 | Unions with all 2^*j* rows | At once | With the cap | Client first | With the cap |
| --- | --- | --- | --- | --- | --- |
| The 3,000 | 1,274 | 12.31 | 3.93 | 1.58 | **1.07** |
| As before, unfiltered | 104 of 300 | 8.33 | 2.41 | 1.21 | **0.84** |
| Low overlap | 0 | 54.71 | 49.92 | 16.65 | **16.15** |
| Containment | 11 | 5.77 | 2.80 | **0.01** | **0.01** |
| Repeated images | 8 | 0.72 | **0.30** | 0.92 | 0.83 |
| Large hidden chains | 73 | 21.46 | 7.34 | 2.94 | **2.05** |
| Separate regions in sight | 0 | 87.34 | 80.57 | 11.44 | **11.38** |
| Separate regions behind hidden names | 0 | 84.44 | 78.77 | 80.53 | **75.33** |

- **The cap helps most where the blocks are large.** Direct counting begins with the sum of all blocks as its upper limit, and that is often far above 2^*j*.
- **Where many rows are visible and few are shown, it does little:** low overlap and the separate regions.
- **Direct at once with the cap isn't narrower than the client with it,** except for repeated images.
- In none of the 51,000 pairs of replies was a limit wider with the cap.

## 6. What is paid for twice

Within one phase nothing is. Across the two phases it is: the client's ledger keeps numbers and not the joint blocks, so direct counting solves them again. At once there is only one phase.

| Client first, enough credit | By the client | Direct | Pairs paid again | Triples paid again | Different choices | At once, for comparison |
| --- | --- | --- | --- | --- | --- | --- |
| The 3,000 | 84,209 | 72,058 | 27,879 | 17,357 | 111,031 | 121,711 |
| … with the cap | 84,209 | 68,077 | 26,339 | 16,347 | 109,600 | 121,266 |
| As before | 6,668 | 4,754 | 1,849 | 1,118 | 8,455 | 9,821 |
| Low overlap | 12,811 | 11,794 | 5,265 | 2,437 | 16,903 | 18,939 |
| Containment | 5,636 | 0 | 0 | 0 | 5,636 | 7,566 |
| Repeated images | 8,362 | 142 | 107 | 5 | 8,392 | 4,748 |
| Large hidden chains | 8,617 | 8,108 | 3,166 | 2,050 | 11,509 | 12,094 |
| Separate regions in sight | 13,345 | 1,049 | 562 | 277 | 13,555 | 162,578 |
| Separate regions behind hidden names | 164,639 | 867 | 485 | 235 | 164,786 | 154,662 |

For the 3,000, 63% of the direct solves after the client repeat what it has paid. Without them the client first would need 9% fewer solves than at once. Now it needs 28% more. The cap saves 2,550 of the 45,236 repeated ones, and it isn't a remedy for them.

## 7. Times

A whole process with its start, for the first 100 families of a class once, or one request five times. Medians of seven rounds in ms, ranges in brackets. Starting and stopping take 0.7 ms.

| Enough credit | At once | With the cap | Client first | With the cap |
| --- | --- | --- | --- | --- |
| Of the 3,000 | 49 (47–50) | 49 (48–69) | 147 (141–148) | 145 (142–193) |
| As before, unfiltered | 30 (28–31) | 30 (29–44) | 78 (75–81) | 76 (73–104) |
| Low overlap | 126 (121–192) | 125 (120–188) | 291 (288–298) | 295 (292–304) |
| Containment | 42 (41–59) | 43 (42–60) | 38 (37–38) | 38 (37–54) |
| Repeated images | 32 (31–49) | 32 (32–40) | 98 (96–132) | 98 (94–99) |
| Large hidden chains | 118 (116–135) | 118 (110–120) | 937 (919–953) | 937 (920–943) |
| Separate regions in sight | 572 (561–576) | 572 (564–581) | 1,609 (1,582–1,641) | 1,597 (1,569–1,633) |
| Separate regions behind hidden names | 583 (581–585) | 588 (579–615) | 2,566 (2,534–2,682) | 2,551 (2,533–2,575) |
| Family 311, five times | 6.3 (5.9–8.5) | 6.1 (5.3–9.1) | 16.4 (15.1–22.1) | 15.5 (15.0–15.9) |
| 24 blocks in 16 regions, five times | 16.3 (15.7–22.5) | 15.9 (15.3–21.5) | 6.3 (5.8–6.6) | 6.4 (5.9–9.3) |

| A credit of 40 | At once | With the cap | Client first | With the cap |
| --- | --- | --- | --- | --- |
| Of the 3,000 | 34 (33–35) | 34 (32–36) | 84 (82–89) | 84 (82–87) |
| Large hidden chains | 103 (102–112) | 103 (100–104) | 756 (741–841) | 743 (734–841) |
| Separate regions in sight | 71 (69–98) | 70 (67–71) | 662 (657–693) | 668 (657–692) |
| Separate regions behind hidden names | 107 (104–150) | 109 (104–124) | stopped | stopped |

- **The cap makes no difference that can be measured,** neither better nor worse. It is made once for each request with at most 11 doublings here, and allocates about 0.3 kB.
- **A credit bounds the solves and not the time of the client first.** For regions behind hidden names it takes longer with a credit of 40 (stopped at 10 s) than with enough (2.6 s). With 53 such blocks one request takes 0.44 s with no credit, 0.43 s with 40 and 0.09 s with enough. The time goes into the limits of a large region in which few pairs are known to be empty: every group of blocks that may share something is looked at. Direct counting at once takes 7 ms at 40.
- **15 blocks that all share something** were stopped at 10 s in all four ways, and are only known to be slower.
- **Live data** is at most 12 MB.

**What one request does,** counted by GHC ([`recorded.txt`](../../agda/ca38r/recorded.txt)): with the cap, each of nine requests solves the same things, takes in the same conditions and makes the cap once. None of these is among the few families where it saves something.

**Method.** The pinned Agda with its own GHC flags. One warm-up, then seven rounds in mixed order, a new process each time, and nothing else on the machine. What was stopped in the warm-up isn't measured again. Live data were measured in one more run each, with GHC's option `-G1` and frequent collections to the end. All requests and ranges are in [`times.txt`](../../agda/ca38r/times.txt), samples in [`raw.csv`](../../agda/ca38r/raw.csv). The times by number of blocks in the second point are single runs.

## 8. Limits

- **The families are random.** How often users' unions are nearly full isn't known, and the gain from the cap depends on it.
- **The cap needs different rows.** It holds for the number of rows of a union, not for a number of search results, which can repeat a row (CA38D, section 4).
- The limits, the credit, the number of solves and the unique payments are proved. Widths, repeated solves between the phases, times, allocation and live data are only measured.
- Solves with the cap inside the client itself weren't tried. CA38D measured what it could save there.

## 9. Recommendation

1. **Offer CA37G's direct count with a credit and the cap as the next step for a caller:** `Run.run at-once with-cap`. It is the smallest option, it was the fastest way to the number in five of CA38K's seven classes, and it is never worse than what has landed. Its credit also bounds its time, as far as it was measured.
2. **Keep the client first as the way to good limits,** with the same cap. I don't propose it by name, since it repeats 63% of its direct solves.
3. **If the client first should become the one way for both,** it needs the joint blocks that it has solved already. That would be a new step, and it could save at most the repeated solves of section 6.

**Whether the capped count is offered by name is Tim's decision.** Nothing that has landed is changed here.

## 10. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the seven modules and the three refused files | Accepted, and refused with the messages they state |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca38r/roots.txt)` | Passed. They reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca38r/run.py record'`, then `measure 7 agda/ca38r/raw.csv` | As in sections 5 to 7. By hand, not in CI. Run with programs that were built once beforehand |
| `python3 -m mypy --strict agda/ca38r/run.py` | Passed |
| `python3 agda/caf3/gate.py inventory --base 6217f961…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. **Trusted for sections 5 to 7 only:** the reader of requests, Agda's compiler, GHC and the Python account.
