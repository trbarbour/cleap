# Report: step CA29D (limits for the union of many blocks from a forest of pairs)

27 December 2026 · Claude for Timothy Barbour · Brief: CA29D in `doc/TASK-AGDA-CA29.md` · Trace [`doc/trace/CA29D.md`](../trace/CA29D.md) · Base `b19ded70933e805712f383c5b68402905aaaf960` · Sources [`agda/clients/CA29D/`](../../agda/clients/CA29D), [`agda/test/refused/CA29D/`](../../agda/test/refused/CA29D), [`agda/ca29d/`](../../agda/ca29d)

## 1. Answer

**Yes: single blocks and pairs give two limits for the number of different tuples that any number of blocks show together.** Let S be the sum of the single blocks, P the sum of all pairs, and F the sum of the pairs on any forest of blocks. Then

> union + F ≤ S ≤ union + P (`forest-inequalities`)

**Each limit is the number in exactly one situation.** Both directions are proved:

- S − F is the union just when the blocks that show a tuple are connected in the forest, for every tuple.
- S = union + P just when no tuple is in three blocks.

**The upper limit is cheap.** A forest over n blocks has at most n − 1 edges, so it needs at most 2n − 1 solutions, and nothing larger than a pair is solved. For 40 blocks of 44 names it takes 15 ms, starting the program included, and for 10 blocks 1.4 ms. Counting all choices of 10 blocks takes 1.5 to 19 s.

The definitions and theorems are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

**A forest is a list of parents.** Each new block stands alone or names one earlier block. A cycle can't be written down, because a block has no name for itself or for a later one.

**The weight of an edge is CA27F's `tuples (joint a b)`.** The names of the two blocks are renamed apart there, so a hidden 1 in one block doesn't contradict a hidden 0 in the other.

**The proof adds one block after another.** A new block X brings what it shows, less what it shares with all earlier blocks together. Call that shared part N.

- N is at least what X shares with its parent. This gives the upper limit.
- N is at most what X shares with each earlier block, added up. This gives the lower limit.

No tuple is counted over all blocks, and no sum over tuples is exchanged with a sum over blocks. The induction needs only CA28P's theorem for two lists without repeats.

## 3. What is proved

The theorems hold for any members that each show finitely many things of a type with decidable equality (`Exact.General`). A member must have a number, and two members a third that shows what they have in common. `OfBlocks` applies them to CA27F's blocks, for any number of blocks, names, selections and conditions:

| Statement | Name |
| --- | --- |
| **union + edges ≤ blocks ≤ union + pairs, for every forest** | `forest-inequalities` |
| The two computed limits, which subtract, enclose the union | `union-between` |
| **The upper limit is the union just when each tuple's blocks are connected** | `at-most-exact` |
| **blocks = union + pairs just when no tuple is in three blocks** | `pairs-exact` |
| Then the computed lower limit is the union too | `at-least-exact` |
| Counting all choices of blocks gives the union | `all-choices` |
| There is a list of the union without repeats | `union-of` |

**What "connected" means here.** `Connected F as v` says: if the blocks are coloured with two colours, and each edge between two blocks that show v has one colour, then all blocks that show v have the same colour. That is connectedness without paths. It doesn't depend on the order of the blocks. The proofs use an equivalent condition on the order: what a new block shares with any earlier one, its parent shows too (`tied-connected`, `connected-tied`).

**The lower limit as a number** is S − P in Agda's subtraction, which stops at 0. So S − P = union can also hold with nothing shown at all. The "just when" is therefore stated for the sum.

**`exactly` is a comparison, not a proposal.** It solves all 2ⁿ − 1 choices of blocks.

## 4. Controls

The first three columns are the lower limit, the number from all rows, and the upper limit.

| Case | Lower | Union | Upper | Name |
| --- | --- | --- | --- | --- |
| No block; one block | 0; 2 | 0; 2 | 0; 2 | `fewest` |
| Three empty images | 0 | 0 | 0 | `empty-images` |
| An empty image in the middle of a chain | 2 | 2 | 4 | `empty-images` |
| The same blocks, both others below the first | 2 | 2 | 2 | `empty-images` |
| Three identical images, any tree | 0 | 2 | 2 | `identical-images` |
| The same, without an edge | 0 | 2 | 6 | `identical-images` |
| Each two share a tuple, all three don't | 3 | 3 | 4 | `triangle` |
| Each two share a tuple, and it is the same one | 3 | 4 | 4 | `one-in-all` |
| Four blocks where neither limit is the number | 0 | 3 | 5 | `both-strict` |

Agda also checks all 2,197 triples of CA28P's thirteen small blocks against a table of all rows (`all-small`).

**Wrong accounts,** each with a passing neighbour:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| All three edges of a triangle are taken off. Three identical images of 2 tuples then have the "upper limit" 0 | `cycle-fails`, `Cycle` | No tuple is in all three |
| A pair that wasn't measured is left out of the lower limit. The "lower limit" is then 4, and the union 3 | `forgotten-fails` | The forgotten pair shares nothing |
| A block names itself or a later one as its parent | `Forward`: no such name exists | The parent is earlier |

**Tested by hand, not in CI.** Eight faults were put into copies of `Forest` and `Exact`, and Agda refused the proofs each time: the whole block as the weight of an edge, pairs left out of the sum, the wrong sum in either limit, the wrong recursion in the exact count, a name that always means the newest block, and each of the two conditions required for the newest block only.

## 5. Compiled

[`agda/ca29d/run.py`](../../agda/ca29d/run.py) compares the program with an account in Python that lists the rows of each block, and knows no store and no classes. **7,197 families of up to six blocks agree** in the sums, both limits and the exact number.

The account also finds, for each tuple, whether its blocks are connected, by a search along edges. In every family the limits are exact just when the theorems say so:

| Families | Number |
| --- | --- |
| The upper limit is the number | 4,992 |
| The lower limit is the number | 4,391 |
| Neither is | 1,327 |

These families are small and random, so the shares say nothing about real queries.

**Solutions and steps.** In a path, neighbours share tuples and other blocks don't, so both limits are the number. With the same image everywhere, the upper limit is the number and the lower one is 0. Steps are those of the store along names, by GHC's own counting.

| Blocks | Engine | Solutions | Steps, path | Steps, same image |
| --- | --- | --- | --- | --- |
| 6 | upper limit | 11 | 1,445 | 1,716 |
| | lower limit | 21 | 3,465 | 4,716 |
| | all choices | 63 | 99,769 | 458,052 |
| 10 | upper limit | 19 | 6,003 | 3,060 |
| | lower limit | 55 | 21,723 | 13,860 |
| | all choices | 1,023 | 31,542,111 | 308,985,732 |
| 40 | upper limit | 79 | 315,588 | 13,140 |
| | lower limit | 820 | 3,958,838 | 235,440 |

**Times.** Seven rounds after a warm-up, interleaved, a new process each time. Medians in ms for the whole process.

| Blocks | Upper limit | Lower limit | All choices | From all rows |
| --- | --- | --- | --- | --- |
| 6 in a path | 0.75 | 0.94 | 6.21 | 1.97 |
| 6 with the same image | 1.01 | 1.60 | 25.7 | not run |
| 10 in a path | 1.44 | 2.55 | 1,460 | not run |
| 10 with the same image | 1.56 | 2.98 | 19,200 | not run |
| 20 in a path | 4.26 | 11.7 | not run | not run |
| 40 in a path | 15.4 | 119 | not run | not run |
| 40 with the same image | 3.51 | 17.4 | not run | not run |

Starting and stopping alone take 0.49 ms, so the rows with few blocks can hardly be told from it. A block in the path of 40 has 44 names, and one in the other family always has 16. All rows were made for the path only up to 6 blocks, because their number doubles with each name, and all choices up to 10 blocks. The largest live data of either limit are 1.39 MB. In the timed rounds no run was stopped. The separate memory run for all choices of 10 blocks with the same image was stopped at the limit of 60 s, so its live data are unknown. Ranges and allocation are in [`times.txt`](../../agda/ca29d/times.txt), the counts in [`recorded.txt`](../../agda/ca29d/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca29d/raw.csv).

## 6. Limits

- **The forest is supplied.** Nothing here chooses a good one. The upper limit depends on it: in the empty-image row above it is 4 or 2.
- **The conditions for exactness are proved, not decided.** No program here tells a client that its limit is the number, except when the two limits meet.
- **The lower limit needs all pairs.** With one pair missing it can be wrong.
- **The number of solutions is counted, not proved.** `run.py` requires it to be n + edges, n + n(n − 1)/2 and 2ⁿ − 1.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca29d/run.py record'`, then `measure 7 agda/ca29d/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca29d/run.py` | Passed |
| `agda/caf2/run.sh roots $(cat agda/ca29d/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base b19ded70933e805712f383c5b68402905aaaf960` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** counts, times and memory. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Use `at-most` with a forest** when a client needs a safe upper limit for many blocks, such as space to reserve.
2. **Compute both limits when pairs are cheap.** If they meet, the number is exact without any triple.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
