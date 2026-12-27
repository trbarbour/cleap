# Report: step CA30F (three blocks, without solving what follows from containment)

27 December 2026 · Claude for Timothy Barbour · Brief: CA30F in `doc/TASK-AGDA-CA30.md` · Builds on [CA28P](REPORT-CA28P.md) and [CA29E](REPORT-CA29E.md) · Trace [`doc/trace/CA30F.md`](../trace/CA30F.md) · Base `087b1f369ed54d39dcb70968ec6951830119a4de` · Sources [`agda/clients/CA30F/`](../../agda/clients/CA30F), [`agda/test/refused/CA30F/`](../../agda/test/refused/CA30F), [`agda/ca30f/`](../../agda/ca30f)

## 1. Answer

**If a pair has as many tuples as one of its blocks, that block lies in the other one, and the triple needn't be solved.** It is the pair of the smaller block and the third one. This is proved in all six directions, and all seven numbers stay CA28P's for any three blocks (`nested-is`).

**One pair can follow as well.** The first block is solved with both others. If it shows the same as one of them, or stands between them in a chain, the last pair is known.

| Blocks, none of them empty | Solved by CA29E | Solved here | 64 names, 20 requests: CA29E, ms | Here, ms |
| --- | --- | --- | --- | --- |
| The first lies in the second | 7 | 6 | 47.5 | 32.9 |
| The first is the middle of a chain | 7 | 5 | 47.2 | 26.8 |
| The same image three times | 7 | 5 | 47.4 | 25.8 |
| The same size, none in another | 7 | 7 | 39.9 | 39.7 |

**It costs nothing that can be measured if nothing is contained.** The pairs are solved anyway, and a containment is seen by comparing two numbers.

**Looking for a containment on purpose doesn't pay.** If only the triple is wanted, it is one solve. With the first block and its pair with the second solved before, that takes 22.4 ms in place of 12.4 where nothing is contained, and as long as before where the first lies in the second (section 6).

## 2. Two blocks of the same size say nothing

x and y have two tuples each and share one. A third block, "x and y differ", also has two. If the sizes were taken as a sign of containment, the triple would be 1. It is 0 (`size-fails`). Only the number of the solved pair counts. In 159 of 8,197 small triples this wrong shortcut gives a wrong number.

## 3. What is proved

For any three blocks with the same number of positions:

| Statement | Name |
| --- | --- |
| \|A ∩ B\| = \|A\| just when A lies in B, and the same for B | `first-within`, `second-within`, `within-first`, `within-second` |
| **The triple is the pair that is left, in all six directions** | `first-in-second`, `second-in-first`, `first-in-third`, `third-in-first`, `second-in-third`, `third-in-second` |
| The last pair follows if the first block shows the same as another one | `first-is-second`, `first-is-third` |
| It follows if the first block is the middle of a chain | `second-through-first`, `third-through-first` |
| **All seven numbers are CA28P's** | `nested-is` |
| The number of the union is right | `in-any-is`, `nested-right` |

The empty cases use CA29E's theorems.

## 4. Controls

All of these hold by `refl`.

| Case | Blocks | Pairs | Triple | Union | Solved | Name |
| --- | --- | --- | --- | --- | --- | --- |
| One block strictly in another, the third apart from both, in all six directions | 2, 4, 4 | 2, 1, 2 | 1 | 6 | 6 | `six-directions` |
| A chain with the first block in its middle | 2, 1, 4 | 1, 2, 1 | 1 | 4 | 5 | `chains` |
| The same chain with the smallest one first | 1, 2, 4 | 1, 1, 2 | 1 | 4 | 6 | `chains` |
| Three equal images | 2, 2, 2 | 2, 2, 2 | 2 | 2 | 5 | `equal-images` |
| Two equal images, the first of them first | 2, 2, 2 | 2, 1, 1 | 1 | 3 | 5 | `equal-images` |
| One empty block | 0, 2, 2 | 0, 0, 1 | 0 | 3 | 4 | `empty-blocks` |
| Same size, none in another, triple empty | 2, 2, 2 | 1, 1, 1 | 0 | 3 | 7 | `same-size` |
| Same size, none in another, triple not empty | 2, 2, 2 | 1, 1, 1 | 1 | 4 | 7 | `same-size` |

The last two have the same six smaller numbers and different triples. So the triple has to be solved there.

Agda also compares all 2,197 triples of CA28P's thirteen blocks (`all-small`), and refuses a containment that is claimed from equal sizes (`SameSize`) and the wrong remaining pair (`WrongPair`).

## 5. Compared with an independent model

[`run.py`](../../agda/ca30f/run.py) lists the rows of each block and finds containment by comparing the sets. **8,197 triples agree** in all numbers and in how many are solved:

| Solved by CA29E | Solved here | Triples |
| --- | --- | --- |
| 7 | 5 | 2,514 |
| 7 | 6 | 711 |
| 7 | 7 | 28 |
| 6 | 5 | 38 |
| 6 | 6 | 453 |
| 4 | 4 | 3,310 |
| 3 | 3 | 1,143 |

These blocks have few names, so containment is common among them. That says nothing about real queries.

## 6. Counted and measured

One request with 64 names. "Steps" are those of the store along names, by GHC's counting. Times are for 20 requests, the median of seven rounds for the whole process.

| Blocks | Wanted | Way | Solved | Steps | ms |
| --- | --- | --- | --- | --- | --- |
| The first lies in the second | all seven | CA29E | 7 | 15,676 | 47.5 |
| | | here | 6 | 6,837 | 32.9 |
| | only the triple | at once | 1 | 8,839 | 21.0 |
| | | containment first | 3 | 4,621 | 20.8 |
| The first is the middle of a chain | all seven | CA29E | 7 | 15,408 | 47.2 |
| | | here | 5 | 4,489 | 26.8 |
| | only the triple | at once | 1 | 8,708 | 21.1 |
| | | containment first | 3 | 11,049 | 30.0 |
| Same size, none in another | all seven | CA29E | 7 | 15,345 | 39.9 |
| | | here | 7 | 15,345 | 39.7 |
| | only the triple | at once | 1 | 8,708 | 12.4 |
| | | containment first | 3 | 10,920 | 22.4 |
| The first is empty | only the triple | at once | 1 | 8,578 | 12.5 |
| | | containment first | 1 | 2,274 | 6.28 |

- **The triple is the largest solve.** Without it, 56% of the steps are saved where the first block lies in the second.
- **"Containment first" looks in one direction only,** the first block in the second. So it finds nothing in the chain, where the containment is the other way round. It wins only where the pair is empty, and that is CA29E's rule.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.51 ms, live data are at most 0.39 MB. Limits of 60 s and 2 GB weren't reached, and every output was compared. Everything for 8 and 32 names, and the ranges, are in [`times.txt`](../../agda/ca30f/times.txt), counts in [`recorded.txt`](../../agda/ca30f/recorded.txt), samples in [`raw.csv`](../../agda/ca30f/raw.csv).

## 7. Limits

- **The order of the blocks matters for the last pair.** It follows only through the first block. The chain with its smallest block first needs 6 solves, and with its middle one first 5.
- **The number of solves is counted, not proved to be the least.**
- **Three blocks only.** With more blocks a containment removes a block from the union altogether. That isn't studied here.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca30f/run.py record'`, then `measure 7 agda/ca30f/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca30f/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca30f/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory`, `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Use `nested` in place of CA29E's `short`** wherever all seven numbers or the union of three blocks are wanted. It never solves more.
2. **Solve the triple at once if only the triple is wanted.**
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
