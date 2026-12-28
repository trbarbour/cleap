# Report: step CA30E (the best forest for the upper limit of a union)

27 December 2026 · Claude for Timothy Barbour · Brief: CA30E in `doc/TASK-AGDA-CA30.md` · Builds on [CA29D](REPORT-CA29D.md) · Trace [`doc/trace/CA30E.md`](../trace/CA30E.md) · Base `087b1f369ed54d39dcb70968ec6951830119a4de` · Sources [`agda/clients/CA30E/`](../../agda/clients/CA30E), [`agda/test/refused/CA30E/`](../../agda/test/refused/CA30E), [`agda/ca30e/`](../../agda/ca30e)

## 1. Answer

**A client can now have the best forest chosen for it, in any order of the blocks, with a test that says whether the choice is the best.** CA29D's upper limit takes the pairs on a forest off the sum of the single blocks. The forest had to be supplied, and each parent had to come before its children in the order given. Now:

- **The order doesn't matter.** Union, single blocks, pairs and lower limit are the same in every order (`same-tuples`, `same-singles`, `same-pairs`, `same-lower`).
- **The limit is always safe** (`union-within`), also when few pairs may be solved.
- **If the test says yes, no order and no forest gives a lower limit** (`lowest-limit`). It said yes in all cases tried where every pair may be solved.

**The cost depends on the blocks.** A pair is solved only when no other edge could be heavier. For 40 blocks with the same image that is 39 of 780 pairs. For 40 blocks in a path it is all 780, and then a fixed star is ten times faster but gives nearly twice the limit.

| 40 blocks | Forest | Pairs solved | Taken off | Limit | ms |
| --- | --- | --- | --- | --- | --- |
| In a path | star, first block | 39 | 16 | 1,264 | 12.3 |
| | chosen | 780 | 624 | 656 | 131 |
| The last holds the others | star, first block | 39 | 16 | 2⁴⁴ + 608 | 12.0 |
| | chosen | 39 | 624 | 2⁴⁴ | 14.1 |
| Same image | star, first block | 39 | 9,984 | 256 | 3.67 |
| | chosen | 39 | 9,984 | 256 | 5.75 |

The path is also the case where a supplied forest is best: a client that knows of the chain needs 39 pairs for the same limit, as in CA29D.

## 2. The three-image example

The images are {0}, {1} and {0, 1}. Both small ones share a tuple with the last one only. In the order given only one edge can be used, since the last block can't be the parent of an earlier one. CA29D's chain and star both give 3. The chosen plan places the last block first and gives 2, which is the number (`late-hub`).

**In 200 of 6,197 small families no forest in the order given is as good as the best one.**

## 3. How it works

**A plan is an order and a forest in one.** Each step picks a member that isn't placed, and may name a placed one as its parent. A block can't be forgotten or placed twice, and no edge closes a cycle, because such a plan can't be written down.

**One function grows a plan from a list of edges** (`Grow.grow`). It takes the first edge that leads from a placed member to another one.

- With the edges of a given forest, in any order and direction, it puts that forest into parent order (`oriented`). The weight stays the same (`oriented-weight`). An edge that closes a cycle is left over, and then there is no answer.
- With all pairs, the heaviest first, it is Prim's algorithm.

**Pairs are solved late.** Two blocks share at most as many tuples as the smaller one shows. That is the first estimate. When an estimate comes first in the list, the pair is solved and put back with its true weight. Two blocks of which one is empty are never solved.

## 4. Why no forest is heavier

**The test.** For each edge in the list with weight or estimate w, its two ends must be joined in the chosen forest by edges of at least w.

**The proof exchanges no edges.** It counts blocks without a parent.

1. Let every edge of a forest G join two blocks that F joins as well. From each block without a parent in F, go to the one without a parent in G that is reached along G. Two starting points never reach the same one. So F has at most as many blocks without a parent, and at least as many edges (`no-more-links`).
2. The weight of a forest is the number of its edges above 0, plus those above 1, and so on. The test makes statement 1 true at each level (`lighter`).

G may have the blocks in any other order. An estimate that is too high can only make the test say no.

## 5. What is proved

| Statement | Name |
| --- | --- |
| A plan places every member exactly once | `name-position`, `position-name` |
| Union, singles, pairs and lower limit are the same in every order | `same-tuples`, `same-singles`, `same-pairs`, `same-lower` |
| **The chosen limit is never below the union, however few pairs are solved** | `union-within` |
| **With the test, no plan has a lower limit** | `lowest-limit` |
| A list of edges that is put into order keeps its weight, for all weights that are the same in both directions | `oriented-weight` |
| No edge is lost while a plan is grown | `weight-kept` |

`Limits` proves them for any members that each show finitely many things, and `OfBlocks` for CA27F's blocks.

**Not proved: that the test always says yes when every pair may be solved.** So the greedy choice itself isn't proved to be the best in general. Each single choice is certified by the test instead. Agda computes a yes for all 2,197 triples of CA28P's thirteen blocks (`all-tested`), and the compiled program for all 6,197 families below.

## 6. Controls

All of these hold by `refl`.

| Case | Union | Limit | Test | Name |
| --- | --- | --- | --- | --- |
| {0}, {1}, {0, 1} | 2 | 2 | yes | `late-hub` |
| {0}, {1} and an empty block: nothing in common, no edge | 2 | 2 | yes | `apart` |
| Two groups that share nothing, given in turn | 4 | 4 | yes | `two-groups` |
| Three times the same image, 2 pairs may be solved | 2 | 2 | yes | `same-images` |
| The same, 1 pair | 2 | 4 | no | `same-images` |
| The same, no pair | 2 | 6 | no | `same-images` |
| Each two share one tuple, all three don't | 3 | 4 | yes | `triangle` |

**Wrong on purpose:** with an estimate that is too low the test says yes to a plan that isn't the best (`too-low`). An estimate that is high enough repairs it (`high-enough`). Agda refuses a parent that isn't placed yet (`TooEarly`), and the theorem on the lowest limit where the test says no (`NotSolved`).

## 7. Compared with all forests

[`run.py`](../../agda/ca30e/run.py) lists the rows of each block, and tries every forest over the blocks. **6,197 families of up to six blocks agree** in the limit, the weight and the plan, with all pairs allowed. For each family a smaller number of pairs was tried as well.

| Families | Number |
| --- | --- |
| The best forest is better than the star with the first block | 1,407 |
| No forest in the order given is as good | 200 |
| The best forest has no edge, with two blocks or more | 851 |
| Too few pairs, and the limit isn't the lowest | 1,567 |
| Too few pairs, the limit is the lowest, and the test doesn't say so | 73 |

In 6,168 of them the best limit is the number of tuples. They are small and random, so that says nothing about real queries.

**Putting into order:** all 3,272 forests of up to six blocks come back with exactly their edges, and 367 sets of edges with a cycle are refused.

## 8. Counted and measured

"All solved" solves every pair first and then chooses in the same way. All three engines agree with numbers worked out by hand. Median of seven rounds in ms for the whole process.

| Blocks | Pairs: star | Pairs: chosen | Pairs: all solved | ms: star | ms: chosen | ms: all solved |
| --- | --- | --- | --- | --- | --- | --- |
| 10 in a path | 9 | 45 | 45 | 1.18 | 2.76 | 2.66 |
| 20 in a path | 19 | 190 | 190 | 3.56 | 12.2 | 11.9 |
| 40 in a path | 39 | 780 | 780 | 12.3 | 131 | 126 |
| 10, the last holds the others | 9 | 9 | 45 | 1.10 | 1.27 | 2.54 |
| 20, the last holds the others | 19 | 19 | 190 | 3.41 | 3.83 | 11.3 |
| 40, the last holds the others | 39 | 39 | 780 | 12.0 | 14.1 | 123 |
| 10 with the same image | 9 | 9 | 45 | 1.37 | 1.57 | 2.92 |
| 20 with the same image | 19 | 19 | 190 | 2.41 | 2.94 | 6.47 |
| 40 with the same image | 39 | 39 | 780 | 3.67 | 5.75 | 20.1 |

- **Solving late saves up to 95% of the pairs** and costs about 4% where it saves none.
- **Choosing itself is cheap.** The two forests of 40 blocks with the same image need the same 39 pairs. The plan and the test add 2 ms.
- **Once all pairs are solved, the lower limit costs nothing more.** Then both limits are known.
- Live data are at most 1.51 MB. Starting and stopping take 0.48 ms.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Limits of 60 s and 2 GB weren't reached. Every output was compared. Ranges are in [`times.txt`](../../agda/ca30e/times.txt), counts in [`recorded.txt`](../../agda/ca30e/recorded.txt), and samples in [`raw.csv`](../../agda/ca30e/raw.csv).

## 9. Limits

- **The lowest limit from a forest needn't be the number.** The triangle in section 6 shows that.
- **The number of solved pairs is counted, not proved.** It is at most what the client allows.
- **When the allowed pairs run out,** the remaining blocks are placed without a parent, even if a solved edge is at hand. CA30R can do better.
- **The first member to be placed is always the newest.** Another one could need fewer pairs.

## 10. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the nine modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca30e/run.py record'`, then `measure 7 agda/ca30e/raw.csv` | As in sections 7 and 8. By hand, not in CI |
| `mypy --strict agda/ca30e/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca30e/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory`, `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 7 and 8 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 11. Recommendation

1. **Give a forest if the query suggests one,** such as a chain. That is the cheapest way.
2. **Otherwise use `Blocks.limit`,** with as many pairs allowed as the client can afford, and show with `heaviest` whether the limit is the lowest of its kind.
3. **Change nothing shared.** CA30R can start from `Grow.start` and its list of estimates.

No decision of Tim's is needed for this step to land.
