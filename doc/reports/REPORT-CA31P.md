# Report: step CA31P (the caller says which pairs to ask first)

28 December 2026 · Claude for Timothy Barbour · Brief: CA31P in `doc/TASK-AGDA-CA31.md` (PR 1259) · Builds on [CA30R](REPORT-CA30R.md) · Trace [`doc/trace/CA31P.md`](../trace/CA31P.md) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` · Sources [`agda/clients/CA31P/`](../../agda/clients/CA31P), [`agda/test/refused/CA31P/`](../../agda/test/refused/CA31P), [`agda/ca31p/`](../../agda/ca31p)

## 1. Answer

**A caller who knows which blocks are neighbours gets the best upper limit with 39 solves instead of 780.** These are 40 blocks of equal size in a path, and the number is 656:

| Solves | CA30R's star | Neighbours along the path | Neighbours in a shuffled order |
| --- | --- | --- | --- |
| 0 | 32 to 1,280 | 32 to 1,280 | 32 to 1,280 |
| 39 | 48 to 1,264 | 48 to **656** | 32 to 1,280 |
| 78 | 80 to 1,232 | 80 to **656** | 64 to 1,248 |
| 156 | 112 to 1,200 | 112 to **656** | 96 to 1,216 |
| 780 | 656 to 656 | 656 to 656 | 656 to 656 |

**The hints don't help the lower limit.** For that the client must know that the other pairs share nothing, and nobody but a solve can say so. So all 780 are still needed before the number is known.

**A wrong hint costs solves and never makes a limit wrong.** That is proved for all hints and every number of solves (`union-around`).

## 2. How it works

A hint is two names of blocks. The hints are asked first, in the caller's order, and take the place of CA30R's first round. Then come CA30R's other two rounds: the pairs that are left, and the triples.

**A hint has no place for a number.** So it can't be taken for a count. What the ledger knows comes from solves only.

**`adjacent` makes hints from an order of the blocks:** each one with the next.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **The number is between the limits, for all hints and every number of solves** | `union-around`, `first-good` |
| The same right after the hints, for every plan. This is CA30R's theorem for any questions, `after-any`, used as it is | `after-hints` |
| If the limits meet, they are the number | `union-known` |
| **A solved pair is free from then on, in both orders,** after any other questions. So hints that come again or reversed cost nothing | `again-free`, `known-later` |
| With CA30R's own first round as the first questions, the run is CA30R's | `star-is-CA30R` |

The first three hold for any members that each show finitely many things (`union-known` is stated for CA27F's blocks only). The others hold for any numbers. A block paired with itself is left out before anything is asked.

## 4. Controls

Three blocks of 2 rows in a path, where neighbours share one row. The number is 4.

| Hints | Limits after two solves | Name |
| --- | --- | --- |
| In the order of the path | 3 to 4 | `good-hints` |
| None: CA30R | 3 to 5 | `good-hints` |
| The same names, but the first two blocks have changed places | 4 to 5 | `changed-order` |
| With repeats, reversed pairs and a block with itself | The same as without them, also in solves | `again` |
| Three blocks that share nothing, any order | 4 to 6, and 6 to 6 after the third | `nothing-shared` |

**Wrong on purpose:** if a hint counts as the best case for its pair, the upper limit is 2, and the number is 4 (`trust-fails`, refused `HintBelieved`). A hint with a number in place of a block is refused by its type (refused `HintAsNumber`).

## 5. Compared with exhaustive counts

[`run.py`](../../agda/ca31p/run.py) lists the rows of each block, for CA30R's 5,197 families of up to six blocks. Each gets random hints, 19,772 in all. Of these 12,488 come again, are reversed or name one block twice.

- The number is between the limits in all 31,661 runs.
- Each pair's cell has the true number, or claims nothing.
- Without the useless hints, limits and solves are the same.

**Random hints are worse than CA30R's star more often than better:** the limits are wider in 1,470 runs and closer in 573. So hints should come from knowledge.

## 6. Counted and measured

40 blocks, median of seven rounds in ms for the whole process. The limits for the first family are in section 1.

| Blocks | Solves | Star | Along the path | As they stand | Shuffled |
| --- | --- | --- | --- | --- | --- |
| Path, in order | 39 | 20.0 | 22.7 | | 19.1 |
| | 780 | 162 | 162 | | 157 |
| Path, blocks changed round | 39 | 18.3 | 25.2 | 19.3 | 19.8 |
| Limits there | 39 | 48 to 1,248 | 48 to **656** | 64 to 1,280 | 32 to 1,280 |
| Equal sizes, nothing shared | 39 | 4.9 | | 4.8 | 5.2 |
| Limits there | 39 | 32 to 640 | | 32 to 640 | 16 to 640 |

- **When the path is changed round, only the caller's order finds it.** The order in which the blocks stand is then as blind as any other. Its lower limit is a little better by chance.
- **For blocks that share nothing no order helps.** The upper limit is the number, 640, from the start, and the lower one needs all pairs.
- **Later solves differ too.** With 78 solves on the changed path the star's lower limit is 80, and 48 along the path.

**Planning costs next to nothing.** To make the 39 hints takes 0.1 MB of memory and no time that shows: 6.0 ms with them against 6.2 ms for reading the request alone. The first limits, without a solve, take about 4 ms more. Neighbours take a little longer to solve than pairs that share nothing, 316,000 steps in the store against 250,000 for the star.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.85 ms, live data are at most 1.66 MB. Limits of 60 s and 2 GB weren't reached. Every output was compared, and checked against a number worked out by hand. Ranges and the families of 20 are in [`times.txt`](../../agda/ca31p/times.txt), counts in [`recorded.txt`](../../agda/ca31p/recorded.txt), samples in [`raw.csv`](../../agda/ca31p/raw.csv).

## 7. Limits

- **The client can't tell that its upper limit is already the number.** It says 48 to 656.
- **How a caller finds a good order is not studied.** The path's order is given here.
- **Hints that name few pairs leave the rest to CA30R's second round,** which is close to blind for equal sizes.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca31p/run.py check'`, and `measure 7 agda/ca31p/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca31p/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca31p/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory`, `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Give hints where the source of the blocks says which ones overlap,** such as neighbouring ranges, and an upper limit is what is wanted.
2. **Without such knowledge keep CA30R's star.**
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
