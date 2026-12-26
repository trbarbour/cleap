# Report: step CA20A (compose the fast payment outcome)

26 December 2026 · Claude for Timothy Barbour · Brief [CA20A](../TASK-AGDA-CA20.md) · Builds on [CA19G](REPORT-CA19G.md), [CA19H](REPORT-CA19H.md) and [CA11H](REPORT-CA11H.md) · Trace [`doc/trace/CA20A.md`](../trace/CA20A.md) · Base `790d90cb` · Sources [`agda/clients/CA20A/`](../../agda/clients/CA20A), [`agda/test/refused/CA20A/`](../../agda/test/refused/CA20A), [`agda/ca20a/`](../../agda/ca20a)

## 1. Answer

**Yes. One client now gives CA19G's fast payments and CA19H's direct status, and the status costs nothing that I could measure.** Median times for payments and status, with up to 120 coins of one and 60 of two and enough fuel:

| Target | Reference | CA19G, index, settled status | CA19H's direct client | **The client** |
| --- | ---: | ---: | ---: | ---: |
| 120, with 61 payments | 1,481 ms | 4,728 ms | 975 ms | **174 ms** |
| 240, with one | 1,426 ms | 1.98 ms | 2.06 ms | **1.60 ms** |
| 241, with none | 1,430 ms | 0.76 ms | 0.77 ms | **0.76 ms** |

- **The whole outcome is proved.** Payments, order, repetitions and status are those of CA11H's generated query, for every target, both bounds, every fuel and every budget of the solver.
- **The compiled client walks once and settles nothing.** GHC's counters show no call of the reference, and none of the functions that settle a skipped subtree. For the status alone it doesn't search at all.
- **It isn't always the best choice.** With a weak guard the reference takes 4.0 ms and the client 7.0. For tiny payments and without fuel the reference is faster too.

## 2. The contract

`Client.fast t b c k m` takes the target, the most coins of one and of two, the solver's budget and the fuel. It is two landed pieces put together:

- the payments of CA19G's `asked true false`, that is the index without the kept ranges;
- the status from CA19H's `rule b c m`, which compares `b + c` with the fuel.

| Statement, for all inputs | Name in `Right` |
| --- | --- |
| **The outcome is CA11H's `result tied t b c m`** | `fast-right` |
| The payments alone are the reference's answers | `payments-right` |
| The solver's budget isn't seen in the outcome | `any-budget` |
| The three controls of section 3 return the same as the client | `reference-first-same`, `settlement-first-same`, `walk-again-same` |

Both theorems that this needs were landed, CA19G's `asked-right` and CA19H's `rule-right`. The proof is a few lines. The question of this step was what the compiled program does.

**The status can't be read from the walk.** Pay 9 with at most four ones and two twos, and fuel 5. The whole tree is refuted at its root, so the walk is finished, but the reference is cut. `Controls.skipped-unseen` shows it, and Agda refuses the opposite claim (`WalkedStatus`).

**One walk serves both fields** because CA19G's result is a data type. The runtime's outcome is a record, and compiled Agda can repeat a search for each field of a record. CA19H found this in CA18B's report, which runs CA15E's search. The client doesn't use that search.

## 3. What the compiled client calls

The program that is counted is the one that is timed, built once more with GHC's counters and no optimisation. Payments and status were asked for, each in a process of its own.

| `t`, `b`, `c` | Fuel | Reference nodes: reference | CA19G's settling | **Client** | Nodes of the pruned walk, the same for CA19H's, CA19G's and the **client** | Skipped subtrees that CA19G settles |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 4, 4, 2 | 5 | 55 | 24 | **0** | 39 | 6 |
| 4, 4, 2 | 6 | 67 | 0 | **0** | 39 | 7 |
| 120, 120, 60 | 90 | 102,214 | 60,493 | **0** | 5,439 | 870 |
| 120, 120, 60 | 180 | 249,061 | 0 | **0** | 9,754 | 1,950 |
| 240, 120, 60 | 90 | 100,013 | 100,007 | **0** | 9 | 2 |
| 240, 120, 60 | 180 | 243,453 | 0 | **0** | 9 | 2 |
| 241, 120, 60 | 90 | 100,011 | 100,011 | **0** | 1 | 1 |
| 241, 120, 60 | 180 | 243,451 | 0 | **0** | 1 | 1 |
| 120, 120, 1 | 121 | 731 | 0 | **0** | 256 | 121 |

The client's count of settled subtrees and of steps along the open unknowns is 0 in every case. All eleven cases are in [`recorded.txt`](../../agda/ca20a/recorded.txt).

**Three controls force the work that the client leaves out**: the reference, the settled status, or the whole walk again, each before the rule answers. They equal the client by theorem, so no comparison of results can notice them. The counts do, exactly: the reference's nodes, the settled subtrees, or twice the nodes of the walk.

**All results were compared too.** 37,913 compiled requests agree with CA11H's account, which solves the equation and doesn't search. They cover 860 small payments with every fuel up to one more than enough, three budgets and all eight programs, and 17 large payments. Three wrong rules for the status are noticed, each at 138 or more of the small payments.

## 4. Times

One host (Xeon, 2.1 GHz, four processors), nothing else running, one build with Agda's own flags. Medians and ranges of seven rounds after a warm-up, in alternating order. Each figure is for one request, collections included, from GHC's own clock. So the start of the process, 0.25 ms, is apart. Quick requests were repeated within one process and divided. Every output was compared, and nothing reached the limits of 60 s and 4 GB.

**Payments and status, in ms.** "Cut" means too little fuel for the whole tree.

| Payment; fuel | Reference | CA19G, no index, settled | CA19G, index, settled | CA19H, no index, rule | **Client** |
| --- | ---: | ---: | ---: | ---: | ---: |
| 120, 120, 60; 180 | 1,481 (1,463-1,612) | 5,205 (5,123-5,296) | 4,728 (4,690-5,149) | 975 (944-988) | **174 (172-178)** |
| 240, 120, 60; 180 | 1,426 (1,402-1,432) | 2.40 (2.34-3.62) | 1.98 (1.94-2.06) | 2.06 (1.98-2.87) | **1.60 (1.55-1.69)** |
| 241, 120, 60; 180 | 1,430 (1,411-1,541) | 0.78 (0.74-0.81) | 0.76 (0.74-0.79) | 0.77 (0.75-0.86) | **0.76 (0.75-1.17)** |
| 120, 120, 60; 90, cut | 554 (542-625) | 1,869 (1,857-1,924) | 1,475 (1,465-1,522) | 778 (765-816) | **93.2 (91.6-97.6)** |
| 240, 120, 60; 90, cut | 531 (525-559) | 378 (376-388) | 376 (371-390) | 2.03 (1.97-2.55) | **1.60 (1.58-2.46)** |
| 241, 120, 60; 90, cut | 538 (532-551) | 377 (370-424) | 375 (370-376) | 0.76 (0.73-0.77) | **0.76 (0.74-0.76)** |
| Target zero: 0, 120, 60; 180 | 1,395 (1,384-1,407) | 755 (752-794) | 714 (706-738) | 83.9 (83.1-85.3) | **18.1 (18.1-18.6)** |
| Weak guard: 120, 120, 1; 121 | 4.02 (3.94-5.14) | 248 (246-281) | 228 (226-231) | 37.6 (36.9-38.2) | **7.02 (6.86-9.44)** |
| Small: 4, 4, 2; 6 | 0.009 | 0.046 | 0.040 | 0.038 | **0.032** |
| No coins: 0, 0, 0; 0 | 0.001 | 0.002 | 0.002 | 0.002 | **0.002** |
| No fuel: 120, 120, 60; 0 | 0.008 | 1.13 | 1.11 | 1.11 | **1.11** |

- **The status is free.** The same walk without any status takes 181 ms (171 to 238) in the first case and 92.6 in the fourth. The two ranges overlap in every case.
- **Each part is needed.** With the index alone, settling costs seconds. With the rule alone, the unknowns are looked up along a list.
- **With one payment or none, the rule decides.** At fuel 90 it saves 375 ms, and the index makes little difference.
- **Where pruning loses:** nearly every branch of the weak guard can still pay, so the hints are extra work. The client is 1.7 times as slow as the reference there, and settling 57 times.

**What the setup costs.** Without fuel nothing is searched, and the client still takes 1.1 ms, for reading the guard, building the index and computing the first hint. It depends on the target: for 241 the whole request takes 0.76 ms, and that is one node.

**A forced second walk shows in the times as well**, in ms:

| Payment; fuel | Client | After another walk | After a reference walk |
| --- | ---: | ---: | ---: |
| 120, 120, 60; 180 | 174 | 348 (343-449) | 1,687 (1,649-1,777) |
| 240, 120, 60; 180 | 1.60 | 3.17 (3.10-3.49) | 1,407 (1,397-1,701) |
| 120, 120, 60; 90, cut | 93.2 | 187 (183-263) | 634 (627-649) |
| 120, 120, 1; 121 | 7.02 | 13.8 (13.5-14.2) | 10.8 (10.6-11.0) |

So GHC doesn't merge the second walk with the first in the optimised program.

## 5. Allocation and live data

Live data come from separate runs that aren't timed, with a full collection after each megabyte of allocation in the long runs and after each 64 kB in the others. They are the most that a collection found, so lower bounds.

| Payment; fuel | Allocated MB: reference | CA19G, index, settled | CA19H | **Client** | Live MB: reference | CA19G, index, settled | CA19H | **Client** |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 120, 120, 60; 180 | 1,570 | 815 | 3,712 | **260** | 0.71 | 1.28 | 0.44 | **1.28** |
| 240, 120, 60; 180 | 1,569 | 6.89 | 8.81 | **6.31** | 0.58 | 0.22 | 0.22 | **0.22** |
| 241, 120, 60; 180 | 1,569 | 2.98 | 2.95 | **2.96** | 0.58 | 0.09 | 0.09 | **0.09** |
| 120, 120, 60; 90, cut | 931 | 467 | 3,152 | **202** | 0.42 | 1.04 | 0.44 | **1.04** |
| Weak guard: 120, 120, 1; 121 | 2.36 | 26.9 | 124 | **10.7** | 0.10 | 0.41 | 0.41 | **0.41** |
| Small: 4, 4, 2; 6 | 0.03 | 0.08 | 0.11 | **0.08** | 0.05 | 0.08 | 0.07 | **0.08** |

The client allocates a sixth of what the reference does in the largest case, and holds up to 1.3 MB instead of 0.7. In the collections it spends 5.8 ms there, and the reference 152.

## 6. Limits

- **One query.** The status rule is about CA11H's `change`. CA19H shows a query with the same payments for which it is wrong. The query with a fee is CA20M's subject.
- **All payments were consumed.** I didn't time a client that stops after the first one.
- **One host and one compiler.** Differences of a few per cent mean nothing here.
- **Counts come from an unoptimised build.** That the optimised one doesn't add a walk follows from the times, not from a count.
- **CA20H had not landed** when I counted and measured. It repairs CA15E's `visit`. All figures are from base `790d90cb`. The client doesn't run that function. CA19H's direct client does, with one field in use.

**Refused files**, each with an accepted twin: `WalkedStatus` (the walk's own status), `OtherOrder` (the payments in the reverse order).

## 7. Recommendation

| Workload | Use |
| --- | --- |
| Many coins and a guard that few sums meet, payments and status | The client. It was 6 to 1,900 times as fast as the reference |
| The status alone | The rule. No search is needed |
| A guard that nearly every branch can meet | The reference's search with the rule for the status |
| A few coins | The reference. The difference is some hundredths of a millisecond |
| A query without a proved status rule | CA19G's settled status, which is right for every guard but can cost more than the reference |

I add no automatic choice between them. How tight a guard is can't be read from the numbers alone, and one weak guard is no basis for a threshold. No decision of Tim's is needed for this step to land.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca20a/run.py check'` takes about nine minutes, `measure 7 <raw.csv>` eight, and `memory` three. CI runs none of them. The raw samples are in [`raw.csv`](../../agda/ca20a/raw.csv), and `run.py table` prints the tables from them. The live data are in [`memory.txt`](../../agda/ca20a/memory.txt).
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca20a/roots.txt)`: exit 0.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit: all eight parts passed.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. The program is compiled with Agda's own flags and `-rtsopts`.
