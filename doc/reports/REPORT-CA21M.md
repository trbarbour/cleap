# Report: step CA21M (measure partial consumption of payment search)

26 December 2026 · Claude for Timothy Barbour · Brief: CA21M in `doc/TASK-AGDA-CA21.md` (PR 724) · Builds on [CA18B](REPORT-CA18B.md), [CA19G](REPORT-CA19G.md) and [CA19H](REPORT-CA19H.md) · Trace [`doc/trace/CA21M.md`](../trace/CA21M.md) · Base `c48309a1` · Sources [`agda/clients/CA21M/`](../../agda/clients/CA21M), [`agda/test/refused/CA21M/`](../../agda/test/refused/CA21M), [`agda/ca21m/`](../../agda/ca21m)

## 1. Answer

**The first of 61 payments, with the right status, takes 5.5 ms instead of 162 ms for all of them.** It enters 186 nodes of the pruned search instead of 9,754. The reference takes 1.4 s for either.

- **This needs a walk that hands out payments one by one.** CA19G's walk doesn't: its first payment is there only when the whole tree was walked. The runtime's search is the same. I wrote a lazy walk from CA19G's own tools and proved that it gives the same list.
- **The direct status is what makes it useful.** With CA19H's rule the status costs nothing. The reference's own status needs the whole search, even for a page without payments.
- **Sometimes the first answer still forces everything:** when there is no payment, or when the only one is found last. No order of evaluation helps there, only pruning.
- **Pruning can cost more than it saves.** If the first payment is found quickly without it, the plain search is faster, up to 49 times (section 4).

## 2. The contract

`Client.some i n t b c k m` is a reply: at most `n` payments behind the first `i`, and a status. Here `t` is the target, `b` and `c` the most coins of one and of two, `k` the solver's budget and `m` the fuel.

| Statement, for all inputs | Name in `Right` |
| --- | --- |
| **The reply is that page of the generated query's answers, with the status of its whole search** | `some-right` |
| The lazy walk gives the list of CA19G's walk, for any tools | `list-same` |
| All payments are the generated query's answers, in order | `payments-right` |
| The strict control gives the same reply | `strictly-same` |
| Two pages that follow one another are one page, for any list | `next-page` |
| The plain search gives the reference's answers | `unpruned-right` |

**The status describes the whole search, not the page.** For target 4 and fuel 3 the first payment is there and the reply says `cut` (`Controls.short`). The refused file `StatusOfPage` claims `exhausted` there. The other refused file, `PageShifted`, gives the second page the first payment.

**The proofs say nothing about forcing.** A lazy and a strict consumer are equal in Agda (`strictly-same`). What each of them forces is observed below, in compiled programs.

## 3. What is forced

GHC's counters say how often each function was entered. "Joined" counts the list cells that pass through a join of two branches, one count for each step. The page "middle" is ten payments behind the first 30.

| `t`, `b`, `c`; fuel | Page | **Client: nodes, joined** | Strict control, nodes | CA19G's walk | Plain search, lazy | Reference |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 120, 120, 60; 180 | none | **0, 0** | 9,754 | 0 | 0 | 0 |
| 61 payments | first | **186, 61** | 9,754 | 9,754 | 2,073 | 249,061 |
| | middle | **6,816, 1,815** | 9,754 | 9,754 | 160,493 | |
| | all | **9,754, 2,130** | 9,754 | 9,754 | 249,061 | |
| 120, 120, 60; 90 | first | **186, 61** | 5,439 | 5,439 | 2,073 | 102,214 |
| 29 payments, cut | middle | **5,439, 1,765** | 5,439 | 5,439 | 102,214 | |
| 240, 120, 60; 180 | first | **9, 2** | 9 | 9 | 6 | 243,453 |
| one payment | all | **9, 4** | 9 | 9 | 243,453 | |
| 241, 120, 60; 180 | first | **1, 0** | 1 | 1 | 243,451 | 243,451 |
| no payment | | | | | | |
| 0, 120, 60; 180 | first | **424, 180** | 424 | 424 | 243,631 | 243,631 |
| one payment, the last leaf | | | | | | |
| 120, 120, 1; 121 | first | **9, 2** | 256 | 256 | 8 | 731 |
| two payments, weak pruning | all | **256, 125** | 256 | 256 | 731 | 731 |

- **Asking for the status doesn't change any count but the reference's.** With its own status the reference enters all its nodes for every page, also for the empty one.
- **The first answer forces the entire search in these cases:** target 241, because there is none to find; target 0, because its payment is the last leaf; and every request to CA19G's walk or to the reference, whatever the target. It's the same for a page behind the last payment, such as "middle" with fuel 90.
- **For target 240 the first payment is found on the leftmost path.** The client saves two list cells, and the plain search saves nearly everything.
- **Only the counts tell the strict control apart.** It prints the same.

All 32 lines are in [`recorded.txt`](../../agda/ca21m/recorded.txt). An empty cell means that I left out the reference for longer pages of the large payments. It enters the same nodes for the first payment as for all.

## 4. Times

For one request, in ms, collections included. Median of seven rounds after a warm-up, and the range.

| Case; fuel | Page | **Client with status** | Strict control with status | CA19G's walk with status | Reference with its status | Plain search, lazy |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 120, 120, 60; 180 | none | **0.0018** (0.0015-0.0019) | 163 (162-165) | 0.0018 (0.0016-0.0019) | 1,404 (1,394-1,416) | 0.0013 (0.0012-0.0015) |
| | first | **5.50** (5.29-5.94) | 166 (163-169) | 165 (161-170) | 1,398 (1,369-1,424) | 10.4 (10.0-13.8) |
| | middle | **101** (96-124) | 165 (158-169) | 164 (158-174) | 1,411 (1,359-1,533) | 918 (870-1,044) |
| | all | **162** (157-210) | 167 (159-170) | 162 (159-177) | 1,412 (1,356-1,506) | 1,426 (1,364-1,622) |
| 120, 120, 60; 90 | first | **5.37** (4.97-5.61) | 87.3 (85.1-94.5) | 89.8 (85.7-95.5) | 519 (512-532) | 10.5 (10.3-11.9) |
| | all | **88.5** (87.2-98.6) | 89.2 (87.1-133.6) | 88.7 (88.1-90.9) | 516 (511-527) | 530 (525-639) |
| 240, 120, 60; 180 | first | 1.64 (1.51-2.11) | 1.64 (1.62-2.45) | 1.62 (1.58-1.66) | 1,339 (1,304-1,353) | **0.033** (0.031-0.045) |
| 241, 120, 60; 180 | first | **0.76** (0.69-1.00) | 0.75 (0.72-1.12) | 0.77 (0.67-0.78) | 1,327 (1,310-1,367) | 1,316 (1,302-1,376) |
| 0, 120, 60; 180 | first | **18.5** (18.1-19.4) | 18.6 (18.0-25.2) | 17.7 (17.0-18.2) | 1,344 (1,339-1,434) | 1,361 (1,329-1,426) |
| 120, 120, 1; 121 | first | 0.84 (0.79-1.29) | 6.74 (6.53-9.71) | 6.82 (6.50-6.99) | 3.77 (3.71-4.93) | **0.038** (0.036-0.041) |
| | all | 6.78 (6.66-7.25) | 6.88 (6.61-9.68) | 6.72 (6.60-6.97) | 3.86 (3.67-4.00) | 3.82 (3.54-4.93) |

- **Without the status the client's times are the same** within the spread: 5.44 ms for the first payment, 163 ms for all. The other columns without status, and the reference with the rule, are in [`table.txt`](../../agda/ca21m/table.txt).
- **Reading all payments one by one costs nothing extra** compared with CA19G's walk, 162 ms each. The extra list cells don't show.
- **Pruning needs preparation.** For easy first payments both searches enter fewer than ten nodes, but the client also builds its index and hints and asks the solver. The plain search has none of that. It is 49 times faster for 240 and 22 times for the weak case, and hopeless for 241 and 0, where the client is 1,700 and 70 times faster.

**Memory.** The first of 61 payments allocates 13.5 MB, all of them 261 MB, and the reference 1,570 MB. Live data stay below 1.3 MB for every request, so partial reading saves time and allocation, and not live memory:

| 120, 120, 60; 180, live MB | Client | Strict control | CA19G's walk | Reference | Plain search |
| --- | ---: | ---: | ---: | ---: | ---: |
| none | 0.05 | 0.85 | 0.05 | 0.71 | 0.05 |
| first | 0.45 | 0.85 | 1.28 | 0.71 | 0.12 |
| all | 0.73 | 0.85 | 1.28 | 0.71 | 0.12 |

## 5. How it was measured

- **Correctness first.** 77,613 compiled requests agree with CA11H's account in Python, which solves the equation: 4,300 pages of small payments with every fuel up to one more than enough, 52 pages of large ones, and three budgets for the client. The payments, their order and the status are compared. Two faulty statuses are noticed, at 740 and 690 pages.
- **Counts** come from a program of its own, built with `-O0 -fhpc`. Each request is one process.
- **Times** come from GHC's runtime, in a program with Agda's usual flags and `-rtsopts`. 117 requests, in alternating order over the rounds, a fresh process each. Quick requests are repeated up to 2,000 times within one process, and the figure is for one. The output is printed and compared each time. The limits were 60 s and 4 GB of heap; none was reached.
- **Nothing else ran.** Intel Xeon at 2.1 GHz, four processors. Starting a process takes 0.24 ms and isn't included.
- **Live data** are the most that a collection found, with a full collection after each megabyte of allocation (64 kB for the weak case). It was measured apart from the times.
- All samples are in [`raw.csv`](../../agda/ca21m/raw.csv), all live figures in [`memory.txt`](../../agda/ca21m/memory.txt).

## 6. Limits

- **Only for this query.** CA18B's `payment` guard is built into the client, and the rule is CA19H's for `change`. Nothing here is claimed for other guards.
- **Two pages asked for one after the other start again.** `next-page` says that nothing is lost or repeated. It doesn't save the second walk.
- **Laziness is a property of the compiled program,** GHC's here. In Agda's own evaluation the first payment may cost something else. I didn't measure it.
- **Which version.** All figures are from base `c48309a1`, before CA20H (#703) landed. The recheck on main after it is recorded in the pull request. This client doesn't use the function that CA20H repairs.

## 7. Recommendation

1. **Use a lazy list wherever a caller may stop early,** together with a status that doesn't come from the walk. Either one alone isn't enough.
2. **Consider the same for CA19G's walk and the runtime's join,** in a step that may change shared code. Reading everything didn't get slower here.
3. **Don't choose between the plain and the pruned search by a threshold on these figures.** Which one finds the first payment sooner depends on where it is, and that isn't known beforehand.

No decision of Tim's is needed for this step to land.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca21m/run.py check'` compares and counts, in about ten minutes. CI doesn't run it.
- The same with `measure 7 <file>` and `memory`; `python3 agda/ca21m/run.py table agda/ca21m/raw.csv` prints the table from the samples.
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca21m/roots.txt)`.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
