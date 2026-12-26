# Report: step CA21G (the completion at a position)

26 December 2026 · Claude for Timothy Barbour · Brief: CA21G in `doc/TASK-AGDA-CA21.md` · Trace [`doc/trace/CA21G.md`](../trace/CA21G.md) · Base `c48309a1` · Sources [`agda/clients/CA21G/`](../../agda/clients/CA21G), [`agda/test/refused/CA21G/`](../../agda/test/refused/CA21G), [`agda/ca21g/`](../../agda/ca21g)

## 1. Answer

**Yes. A completion can be selected by its position, and its position found again, without listing the table.** `Position.selected` returns the row at a zero-based position of CA20C's path order, with the route of its path and its fate. `ranked` is the inverse.

**Selection is indexing into the actual list, for every number** (`select-list`, `select-row`). Positions past the end are refused, and only those (`served`, `refused-past`).

**Both round trips hold on their domains.** The row selected at k has rank k (`select-rank`). A consistent row has a rank, and selecting there gives it back (`has-rank`, `rank-select`). A row that contradicts an earlier decision, or gives one key two bits, has no rank.

**Compiled, a request takes one comparison for each open requested key,** wherever the position is. For 12 keys the last position takes 12 comparisons. In the list it takes 4,096 steps.

All this holds for every tree, fuel and list of decisions, if the request names every key that is drawn while open. The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

At a paid split all rows of the false side come first. **Their number depends only on the request and the decisions, not on the tree below:** it is 2 to the number of requested keys that are still open (`places-size`). So one comparison picks the side, and on the true side that block is subtracted.

At the end of a path the rows that are left are in lexicographic order. The same comparison picks each open requested key's bit (`row-at`).

The rank goes the same way down, follows the row's own bits, and adds the block at each true one (`rank-of`, `index`).

**Coverage is what makes the block sizes right.** If the request leaves a drawn key out, the list has more rows than the sizes say, and the selector serves too few (`uncovered`).

## 3. What is proved

| Statement | Name |
| --- | --- |
| For every k: the selection is the list's member at k, or nothing if there is none | `select-list`; `select-row` for CA20C's own `by-path` |
| Every k below the length is served, and every other k is refused | `served`, `refused-past` |
| Selected at k, then the rank is k | `select-rank` |
| Rank k, then selected at k with the row's own route and fate | `rank-select` |
| Every consistent row has a rank, and every selected row is consistent | `has-rank`, `selected-consistent` |
| The route and fate that are returned are CA20C's `fate` of that row | `selected-fate` |

The list `all-places` pairs each completion with the end it belongs to. Its rows are `by-path` (`its-rows`).

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| All eight positions of the three-bit example, and one past the end | Row, route and value of each, then a refusal | `three-places` |
| The ranks of its rows in lexicographic order | 0 1 2 3 4 6 5 7 | `three-ranks` |
| x requested twice | Two positions. A row with two different bits has no rank | `repeated`, `TwoBitsOneKey` |
| x decided before | Four positions. A row against the decision has no rank | `preset` |
| An unused key, first in the request | Two rows in each path | `unused` |
| Failures and halts | They have positions like any other end | `mixed-places` |
| No fuel | The table's order | `no-fuel` |
| 64 keys | First, last, both sides of the middle, and one past the end, inside Agda | `wide-ends` |

**The lexicographic selector fails** at position 5 of the three-bit example (`not-lexicographic`, `LexicographicSelector`). It is right at the first five positions and at the last (`lexicographic-neighbours`), so a test of the ends would miss it.

`LexicographicSelector` and `TwoBitsOneKey` are refused files, each with an accepted twin.

**Tested by hand, not in CI.** Seven faults were put into copies of `Position`, and Agda refused the proofs each time: the first block not subtracted, not added in the rank, or taken as the whole table; a wrong bit in the route; no range check; no consistency check; and a halt called a failure.

## 5. The compiled comparison

[`agda/ca21g/run.py`](../../agda/ca21g/run.py) compares the program with an account in Python. That account lists the assignments, follows each one, and sorts them by the bits that their paths paid for. It knows no blocks and no sizes.

**75,780 requests agree:** 8,140 random queries, at each position and two past the end. They have at most four different keys and fuel 0 to 4. Each answer has the row, fate, route and the rank back. In 3,263 of the queries path order isn't the table's order. The lexicographic selector is wrong at 19,183 positions. Ten malformed requests are refused.

What one request enters, by GHC's own counting (`-fhpc`), for a tree with three paths:

| Keys | Position | Comparisons | Block sizes, rank included | Solver | List: steps | List: solver |
| --- | --- | --- | --- | --- | --- | --- |
| 12 | First | 12 | 13 | 0 | 1 | 29 |
| 12 | Middle | 12 | 15 | 0 | 2,049 | 2,095 |
| 12 | Last | 12 | 36 | 0 | 4,096 | 6,198 |
| 256 | First | 256 | 257 | 0 | not run | |
| 256 | Last | 256 | 768 | 0 | not run | |

`Solver` is every function of CA15A's `Solve` and CA13H's `Enumerate`. **For the first position the list is as good:** it is made lazily, so only one row is computed. The gain is at late positions. [`recorded.txt`](../../agda/ca21g/recorded.txt) also has 4, 8 and 64 keys.

## 6. Limits

- **Coverage has to be supplied.** The selector doesn't check it.
- A block's size takes CA18D's `need`, which looks up the open keys of the rest of the request each time. Its steps are not in the table above. So the work grows faster than the width.
- The position is about one fuel. With more fuel a halted end is split, and its rows can be reordered among themselves.
- Selection by position among the successes only isn't offered. CA20C's order has the failed and halted rows, too.
- Keys are fixed in the tree. **Nothing was timed.**

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca21g/run.py record'` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca21g/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base c48309a1e6ad5744a1ea54d5d133a3edde6903cf` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs the eight parts on the PR |

**Proved:** sections 1 to 3, for all cases. **Tested:** section 4 by computation inside Agda, section 5 on finite cases. **Observed in compiled code:** the entries in section 5. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

## 8. Recommendation

1. **Use `selected` for a page or a sample of a wide table.** Use the list to read from the start.
2. **Keep the fuel with a stored position.** The number alone doesn't say which order it belongs to.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
