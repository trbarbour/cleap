# Report: step CA28L (the least fuel for k solutions)

27 December 2026 · Claude for Timothy Barbour · Brief: CA28L in [`doc/TASK-AGDA-CA28.md`](../TASK-AGDA-CA28.md) · Builds on [CA25L](REPORT-CA25L.md) and [CA26S](REPORT-CA26S.md) · Trace [`doc/trace/CA28L.md`](../trace/CA28L.md) · Base `21913562038502df851c7ddf21934cee070b20b7` · Sources [`agda/clients/CA28L/`](../../agda/clients/CA28L), [`agda/test/refused/CA28L/`](../../agda/test/refused/CA28L), [`agda/ca28l/`](../../agda/ca28l)

## 1. Answer

**The least fuel for k solutions of a x + d y = t is the price of one solution, and arithmetic says which one.** No solution is walked. For all worths above 0, every target, both bounds and every k:

- with the fuel that `Least.least` gives there are at least k solutions, and with any smaller fuel there are fewer (`Right.least-right`);
- if it gives nothing, no fuel is enough (`Right.impossible`).

**After the search for the line it takes at most 32 operations** (`Work.least-cost`), whatever k is. Several values of k share that search.

| Least fuel for 250,000 of 500,001 solutions of 2 x + 3 y = 3,000,000 | ms |
| --- | --- |
| By the rule, with the search for the line | 0.0033 |
| By halving, with CA26S's count at 21 or so fuels | 0.0162 |
| By the list of the solutions | 148 |

## 2. The rule

The line has n + 1 solutions. CA26S finds the first one, the two steps and n. A solution's price follows from its number.

| Worths | How prices go along the line | The k-th cheapest is |
| --- | --- | --- |
| a < d | never fall | number k from the front |
| a > d | never rise | number k from the end |
| a = d | the same between the ends, and not more at the ends | k = 1: the cheaper end. k = 2: the other end. From k = 3 on: any one between |

Between the ends the price is an arithmetic progression, with the difference of the two steps. An end can be cheaper by one unit, because a number that is 0 saves one. So the progression alone is wrong at the ends: 24 with 2 and 3 costs 13, 15, 16, 17, 17 (`Controls.rising`).

k = 0 takes no fuel. If several solutions cost the same, the same fuel is given for each of their k, and more than k of them come at once. A common divisor needs no special case, since CA25L's steps are the least ones.

## 3. The generated queries

**The rule is proved for four queries that are generated from source** (`Generated`): CA11H's `change`, x + 2 y = t, CA26L's 2 x + 3 y = t with either number drawn first, and CA23N's x + y = t. Each gives as many answers as CA25L's two draws, with the same status, at every fuel.

Other worths have no generated query yet. For them the theorem is about CA25L's draws.

## 4. The last solution and the end of the search

**The search ends at b + c, and the last solution can come before.** For x + 2 y = 4 with bounds 4 and 2 all three are there at 5, and the status is `cut` until 6 (`Controls.last-and-end`). In the review's case, x + y = 3 with bounds 4, the ends come at 6, the rest at 7, and the status changes at 8 (`review`).

- The last solution never comes after b + c (`Right.before-end`), and from there on their number stays (`all-there`).
- The status depends on b + c alone (`status-at`).
- They fall together only if a solution costs b + c, such as the one of target 0.

`least` tells a client before any search that no further answer will come after a certain fuel. The status can't.

## 5. Compiled

**Counted** ([`recorded.txt`](../../agda/ca28l/recorded.txt)): one point and one price for each k, no step along a list, and one search for the line however many k are asked for.

**Measured**, median of seven rounds (range):

| Request | ms, with collections | Allocated MB |
| --- | --- | --- |
| 2 and 3, 500,001 solutions: search for the line only | 0.0026 (0.0024-0.0036) | 0.0105 |
| The line and the least fuel for 250,000 | 0.0033 (0.0024-0.0041) | 0.0097 |
| The same by halving | 0.0162 (0.0118-0.0205) | 0.0357 |
| The same by the list | 148 (130-169) | 129 |
| The line and 1,001 fuels | 0.87 (0.67-0.99) | 5.51 |
| 1,000 and 1,001, 101 solutions: search for the line only | 0.0847 (0.0762-0.1110) | 0.20 |
| The line and the least fuel for 50 | 0.10 (0.08-0.11) | 0.20 |
| 1 and 2, 31 solutions: the line and the least fuel for 16 | 0.0021 (0.0016-0.0026) | 0.0057 |
| The generated search once, with that fuel | 25.7 (23.4-33.7) | 68.4 |

**The first search is the larger part for large worths.** It makes up to d - 1 tests for the step and up to d for the first solution (CA26S). For 1,000 and 1,001 that is 1,001 tests and nearly all of the time. For small worths, reading and printing the request is most of it.

Live data: 0.05 MB for the rule, 53 MB for the list ([`memory.txt`](../../agda/ca28l/memory.txt)).

## 6. How it was measured

- **Correctness first.** 59,528 compiled requests agree with a model in Python that tries all pairs within the bounds and sorts their prices. The 10,000 small lines have worths from 1 to 5, bounds from 0 to 4 and targets from 0 to 15, with every k up to more than there can be.
- **Large numbers.** Four more requests, by the rule and by halving, have bounds of 2^65. The expected fuels were worked out by hand. The first version stopped halving after 64 steps and gave 2 in place of 1 there, which the review of the PR found. It now has b + c steps, which is always enough.
- **The searches alone give the same fuels.** 1,375 lines were searched at every fuel up to one more than b + c, most of them by the four generated queries and the rest, for 4 and 6, by the draws. The first fuel with k answers is the rule's, for every k.
- **Three simpler rules fail on the small lines,** of 4,865 cases. The k-th solution in search order is wrong in 488, the least price with one more unit for each solution in 511, and going on from the cheaper end for equal worths in 136.
- **Counts** come from a program of its own (`-O0 -fhpc`), one process for each request.
- **Times** come from GHC's runtime, with Agda's usual flags and `-rtsopts`: nine requests, in the opposite order in every second round, after a warm-up. Quick requests are repeated within one process, up to 5,000 times. The start of the process, 0.33 ms, isn't counted. Every output was compared. The limits of 60 s and 4 GB weren't reached, and nothing else of mine ran.
- Intel Xeon at 2.1 GHz with four processors. Samples in [`raw.csv`](../../agda/ca28l/raw.csv).

## 7. Limits

- The fuel is for a search from the beginning. What a saved search still needs is another question.
- The operations are formal, and each counts as one whatever the size of the numbers.
- Two worths only, each with an upper bound.

## 8. Recommendation

**Use `least` where a client asks for a number of answers and has to choose the fuel.** It replaces trying larger and larger fuels.

No decision of Tim's is needed for this step to land.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca28l/run.py check'` compares and counts, in about 4 minutes. CI doesn't run it.
- The same with `measure 7 <file>` and `memory`; `python3 agda/ca28l/run.py table agda/ca28l/raw.csv` prints the table from the samples.
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca28l/roots.txt)`: passed.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit. Its parts run in CI, and not here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. No holes or unresolved assumptions. Trusted besides: GHC, its counters, and the Python model.
