# Report: step CA26F (the winners of a block, by number, in the order of the request)

26 December 2026 · Claude for Timothy Barbour · Brief: CA26F in `doc/TASK-AGDA-CA26.md` · Trace [`doc/trace/CA26F.md`](../trace/CA26F.md) · Base `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b` · Sources [`agda/clients/CA26F/`](../../agda/clients/CA26F), [`agda/test/refused/CA26F/`](../../agda/test/refused/CA26F), [`agda/ca26f/`](../../agda/ca26f)

## 1. Answer

**Yes: each winning assignment of a block has a number, and the row and the number can be computed from each other** without a list. The order is that of the request: `false` first, the first requested key slowest. `row-of` gives the row with a number, `number-of` the number of a row, and `page` consecutive rows.

**The count comes first.** `digits` gives c when there are 2^c winners, and `nothing` when the block is impossible. A number of 2^c or more gets no row, and a row that doesn't win gets no number.

**The block's conditions are solved over the request, not over the block.** With the first requested key as the oldest unknown, CA13H's store already leaves open exactly one position per free class, the first one in the request. The bits there, read as a binary number, are the row's number.

**Compiled, 8 winners of 2^48 take 3 ms for 64 requested keys, and 8 of 2^192 take about 52 ms for 256,** wherever the page starts.

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. Why this order needs no search for classes

**A store defines an unknown only by older ones.** So the oldest member of a class can't be defined, and stays open. All later members are copies of it, some of them complemented. CA15A makes the first position of a row the oldest unknown. Give it the request as the row, and "oldest" means "first in the request".

**A complemented class needs no sign to be turned.** The block may name y first and say y ≠ x. If the request has x first, x is the open one, and its own bit decides the half.

**How the conditions move.** Each key of the block becomes its first position in the request, or the bit decided for it earlier. CA19B's `told` adds the decided bits and the repeated names of the request. Then CA15A solves all of it once.

**A requested key outside the block is in no condition.** It stays open and takes a digit like any other.

**No power of two is needed.** The last digit is the number's remainder by two. A number is too large if something is left when the digits are used up.

## 3. What is proved

| Statement | Name |
| --- | --- |
| A moved condition holds of a row if and only if the block's own holds under the row's assignment, for every row | `place-value`, `carried-right` |
| The winners are CA19B's `solved` list for the moved conditions | `winners-solved` |
| **`row-of` is indexing into the list of winners, at every number** | `row-winner` |
| **The two are inverse, in both directions** | `number-row`, `row-number` |
| A row has a number if and only if it is a winner | `numbered`, `number-wins` |
| There are 2^c winners, or none, and a number is served if and only if it is below that | `how-many`, `served` |
| `page` is the same page of the filtered table | `page-winners` |
| c is CA24K's number of free classes when all requested positions are selected | `free-digits` |
| No row is there twice | `winners-once` |
| A winner is a row whose assignment has a result in CA20C's specification | `by-result` |
| **Under coverage, with an exhausted search, the winners are the rows of CA22G's list, in another order** | `winners-found` |
| Fuel for each open key of the block is enough for that | `enough` |

`winners` is the specification: the list of CA20C's assignments, filtered by the block's guards. Fuel plays no part until the last two lines.

**Coverage** is needed only where the search comes in. The inverse laws, the count and the order hold for any request. Without coverage an unnamed key counts as `false`, as in CA20C, so an answer of the search can be without a winner here (`uncovered`).

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| Complemented class: y ≠ x, request x, y, z | 010, 011, 100, 101, then nothing | `unlike-rows`, `unlike-filtered` |
| The number of a winner and of a loser | 2, and none | `unlike-back` |
| Repeated names in the request and in the block | Four rows, both copies alike | `twice-rows`, `twice-filtered` |
| A key that must differ from itself | No digits, no row | `against-itself` |
| Impossible block, and one with a single solution | None, and one row with number 0 | `impossible`, `possible` |
| Earlier decisions | None, or half of the rows | `decided-before` |
| No requested key | One empty row, or none | `nothing-asked` |
| Pages in the middle, across the end, and past it | 2, 1 and 0 rows | `pages` |
| 65 keys, 2^64 winners | The last one is found, the next number refused | `long` |

**Three wrong accounts,** each with a passing neighbour:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| CA22G's numbers, which follow the block's own draws | `not-path-numbers` | Not a neighbour: the same four rows (`by-paths`) |
| The numbers of the block's own solutions | `not-block-order` | The block draws in the order of the request |
| A digit for each requested key | `not-all-digits` | No guards |

The refused files `BlockOrder` and `DigitForEach` hold the last two, each with an accepted twin.

**Tested by hand, not in CI.** Nine faults were put into copies of `Digits` and `Block`, and Agda refused the proofs each time: a wrong last digit, a defined bit not checked, a digit for a defined position, halving that rounds up, a copy without the bit it copies, a decided key taken as `false`, ≠ moved as =, the decided bits and repeated names left out, and a page that doesn't go on.

## 5. Compiled

[`agda/ca26f/run.py`](../../agda/ca26f/run.py) compares the program with an account in Python that tests every assignment, and knows no store, class or digit. **18,878 pages with 13,719 rows agree,** by number, from the filtered table and from the solver's list. So do the 3,600 counts, and the number or its absence for each of 18,000 assignments. 491 queries have winners beside losers. CA22G's numbers are noticed in 987 of 13,643 covered pages.

**What one request enters,** by GHC's own counting, for the last 8 winners. In these loads half of the keys are in the block, in pairs that must differ, and the block draws them backwards:

| Request | Way | Equations solved | Steps from a number to a row | Tests of a row | Steps of the solver's list |
| --- | --- | --- | --- | --- | --- |
| 16 keys | by number | 4 | 136 | 0 | 0 |
| | table | 0 | 0 | 87,296 | 43,779 |
| | solver's list | 4 | 0 | 0 | 4,125 |
| 256 keys | by number | 64 | 2,056 | 0 | 0 |

**The work by number doesn't depend on where the page starts.** The two controls grow with the place of the page.

**Times.** Seven rounds after a warm-up, interleaved, a new process each time, one request in each. The time is that of the whole process, and starting and stopping alone take 0.91 ms.

| Request, last 8 winners | Way | Median ms (least to most) | Allocated MB |
| --- | --- | --- | --- |
| 8 keys | by number | 0.81 (0.66 to 0.95) | 0.17 |
| | table | 1.12 (1.05 to 1.47) | 0.83 |
| | solver's list | 0.69 (0.65 to 1.43) | 0.19 |
| 16 keys | by number | 0.96 (0.81 to 1.31) | 0.31 |
| | table | 112.21 (107.89 to 117.00) | 491.17 |
| | solver's list | 1.97 (1.73 to 2.27) | 1.71 |
| 64 keys | by number | 3.15 (2.83 to 5.04) | 3.21 |
| 256 keys | by number | 53.43 (50.93 to 90.72) | 88.52 |

With 8 keys the times can't be told from starting and stopping. The first page of the solver's list is as cheap as the page by number. The largest live data are 1.23 MB, in one more run with a small heap. No run was stopped or skipped. The controls aren't run beyond 16 keys. All loads are in [`times.txt`](../../agda/ca26f/times.txt), the counts in [`recorded.txt`](../../agda/ca26f/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca26f/raw.csv).

## 6. Limits

- **One block only.** For a plan with splits each block has its own winners, and in the order of the request they can lie between each other. Nothing here merges them.
- **Not linear in the width.** The names of the request are compared pairwise, and a copied bit is looked up along the row. From 64 to 256 keys the time grows about seventeenfold.
- **Each row of a page is made on its own.** Neighbouring rows share no work.
- The rows come without the block's result. It can be computed from the row.
- The guards are CA14C's: equal and different, joined by "and".

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca26f/run.py record'`, then `measure 7 agda/ca26f/raw.csv` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca26f/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base aa683e364f5bcb4fb99c9f21cb377e7c0590e88b` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** sections 1 to 3 without the costs, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** entries and times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Use `page` and `number-of`** for the winners of a single block in the order of the request. Make `solutions` once and keep it.
2. **Ask `digits` first.** It says how many there are before any row is made.
3. **Keep CA22G's numbers** where the order of the paths is wanted. The two numberings must not be mixed.
4. **For general plans,** solve each block over the request in this way first. What is then missing is a way to count, over all blocks, the winners before a given bit.
5. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
