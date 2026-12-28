# Report: step CA32E (pairs proved to be apart, without a solve)

28 December 2026 · Claude for Timothy Barbour · Brief: CA32E in `doc/TASK-AGDA-CA32.md` (PR 1315) · Builds on [CA31P](REPORT-CA31P.md) and [CA31R](REPORT-CA31R.md) · Trace [`doc/trace/CA32E.md`](../trace/CA32E.md) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` · Sources [`agda/clients/CA32E/`](../../agda/clients/CA32E), [`agda/test/refused/CA32E/`](../../agda/test/refused/CA32E), [`agda/ca32e/`](../../agda/ca32e)

## 1. Answer

**A path of 40 blocks is counted exactly with 39 solves instead of 780.** With the hints of CA31P the upper limit was exact after 39 solves, and the lower limit waited for the other 741 pairs. These pairs share nothing. A test of the conditions proves that for each of them, and the proofs go into the ledger as zeros before the first solve.

| Blocks | The number | Pairs with a proof, of 780 | Solves until the limits stay the same | ms |
| --- | --- | --- | --- | --- |
| 40 in a path, in order or changed round | 656 | 741 | 39 instead of 780 | 37 instead of 276 |
| 40 in a ring | 640 | 703 | 77 instead of 780 | 51 instead of 258 |
| 20 rows and 20 columns of a table | 2,160 | 380 | 400 instead of 780 | 63 instead of 113 |
| 40 with two images | 512 | 400 | 58 instead of 78 | 15.4 and 15.7 |

**The limits are proved for whatever is tried.** The number stays between them for any pairs, hints, weights and parts. A test that fails changes nothing.

## 2. How it works

**A block's marks are read once.** At each position a mark is the bit that a condition of the form "is 0" or "is 1" fixes there. Two tests use them:

- **By position:** the two blocks fix different bits at one position.
- **By weight:** the caller gives each position a weight. The marks give the least and the greatest sum of the weights of the ones. If one interval ends before the other begins, the blocks are apart. Intervals that touch aren't.

**A test comes with its proof.** `Way` holds what is read off a block, the test, and a proof that the test is right. The client takes a `Way`, so a test without a proof can't put a zero into the ledger.

**After that everything is CA31R's.** The first round has the caller's hints, and the other rounds are CA31R's. CA31R's client passes over pairs that are known, so a hint for a pair with a proof costs nothing.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **A pair that passes a test has the number 0** | `right`, `apart-empty`, `zeros-empty` |
| Every tuple of a block has the bits that its marks name | `marks-fit` |
| The zeros make the ledger that solving these pairs would make | `zeros-are-answers` |
| **The number is always between the best limits,** after any parts | `union-around` |
| If the best limits meet, they are the number | `union-known` |
| **No solve is paid for a pair with a proof,** in either order of its members | `never-paid` |
| **With these marks, no choice of weights proves a pair apart that the test by position doesn't** | `positions-enough` |

The third, fourth and fifth lines hold for any members that each show finitely many things, and any pairs known to be empty.

**The last line settles which test to use.** Intervals need one comparison for each pair in place of one for each position. They can never find more.

## 4. Controls

| Case | What it shows | Name |
| --- | --- | --- |
| CA31P's path of three blocks | Only the ends are apart. Two solves give the number 4, and a third is given back | `ends-apart`, `two-solves` |
| The same blocks in another order | Another pair is found, with no hint about it. Two solves again, also with the wrong neighbours as hints | `other-order` |
| Some of the pairs are tried | Only these can get a zero | `some-tried` |
| Sums 0 to 1 and 1 to 2 | They touch, no proof, and one tuple is shared. 0 to 1 and 2 to 3 have a proof | `touching`, refused `Touching` |
| Opposite bits for a name that isn't shown | No proof, and both blocks show the same two tuples. With the name shown there is a proof | `hidden`, refused `Hidden` |
| "The bits are equal" and "the bits differ" | They are apart, and no test sees it | `unseen` |
| Weights that don't fit | Fewer proofs, nothing wrong | `poor-weights` |

**Wrong on purpose:** a test that takes intervals that touch for apart gives the three blocks a lower limit of 6, and the number is 4 (`all-taken`). `Way` refuses such a test, since the proof is missing.

Thirteen faults were planted in `Apart.agda` and `Ready.agda`. Twelve were refused at once. A client that forgets the hints was not, and the control `hint-first` was added for it.

## 5. Compared with exhaustive counts

[`run.py`](../../agda/ca32e/run.py) lists the rows of each block, for 8,197 families of up to six blocks, with random hints and weights. It works out the two tests again from the text of the conditions.

| Pairs | Number |
| --- | --- |
| All | 53,296 |
| Apart, by the rows | 24,250 |
| Of these, neither block is empty | 8,876 |
| Proved by position | 4,703 |
| Of these, neither block is empty | 3,147 |
| Proved by random weights | 1,662 |

- Every pair with a proof is apart, and the program found just the pairs of the Python account.
- The number was between the limits after every solve, and they never got wider.
- **With the test by position no family took more solves,** and 1,715 took fewer. The last limits were never wider. This was observed and isn't proved.

All families together take 36,712 solves instead of 39,731, with looks between the rounds. The shares say nothing about real queries.

## 6. Counted and measured

20 parts of 39 solves, a look after every 39, and for the ten bits 5 parts of 9. Counts are GHC's, times are the median of seven rounds in ms for the whole process.

| Blocks | Way | Proofs | Tests that fail | Positions or intervals compared | Solves | Steps along names in the store | ms |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 40 in a path | None | | | | 780 | 3,902,769 | 276 |
| | By position | 741 | 39 | 15,340 | 39 | 315,588 | 36.9 |
| | By weight | 741 | 39 | 780 | 39 | 315,588 | 34.8 |
| 40 in a ring | None | | | | 780 | 3,745,473 | 258 |
| | By position | 703 | 77 | 16,042 | 77 | 500,425 | 50.5 |
| | By weight | 703 | 77 | 780 | 77 | 500,425 | 50.2 |
| 20 rows and 20 columns | None | | | | 780 | 210,380 | 113 |
| | By position | 380 | 400 | 7,020 | 400 | 121,560 | 63.1 |
| | By weight | 190 | 590 | 780 | 590 | 162,550 | 79.9 |
| 40 with two images | None | | | | 78 | 31,412 | 15.7 |
| | By position | 400 | 380 | 7,400 | 58 | 24,972 | 15.4 |
| Ten bits | None | | | | 45 | 3,925 | 3.7 |
| | By position | 0 | 45 | 495 | 45 | 3,925 | 3.7 |

- **The tests are cheap.** Alone, with reading the request, they take at most 12.7 ms, and in these requests no difference between the two tests is outside the ranges, except where one finds fewer pairs.
- **Where nothing is found, no loss could be measured** (ten bits). No solve is saved there either.
- **The rows and columns don't meet at the end.** Their limits are 2,160 and 2,502, with and without tests. The proofs only bring them earlier.
- **One weight for each position can't tell rows and columns apart at the same time.** The weights used here number one of the two kinds. So the 190 pairs of the other kind fail.
- In the ring the last block says that two names are equal or differ. Marks don't see that, so its 37 pairs with blocks that aren't next to it fail, and are solved.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.68 ms, live data are at most 2.17 MB, measured in a further run with frequent collections. Limits of 60 s and 2 GB weren't reached. Every output was compared, and checked against a number worked out by hand. Ranges are in [`times.txt`](../../agda/ca32e/times.txt), counts in [`recorded.txt`](../../agda/ca32e/recorded.txt), samples in [`raw.csv`](../../agda/ca32e/raw.csv).

## 7. Limits

- **Only conditions "is 0" and "is 1" are seen.** Bits that follow from "equal" and "differs" aren't worked out.
- **A block that is empty by itself has no special test.** Its marks may be apart from no other.
- **Not proved:** that zeros never cost solves, and that they never make the last limits wider. Both held in all comparisons.
- **All pairs are tried here,** which grows with the square of the number of blocks. A caller can name fewer.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca32e/run.py record'`, and `measure 7 agda/ca32e/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca32e/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca32e/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory`, `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Test all pairs by position before solving,** in clients that count unions of blocks. It is cheap, safe, and was never worse.
2. **Use weights only for blocks with many positions,** where one sum tells them apart.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
