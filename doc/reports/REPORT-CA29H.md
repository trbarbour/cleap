# Report: step CA29H (selection that stops counting early)

27 December 2026 · Claude for Timothy Barbour · Brief: CA29H in `doc/TASK-AGDA-CA29.md` · Trace [`doc/trace/CA29H.md`](../trace/CA29H.md) · Base `b19ded70933e805712f383c5b68402905aaaf960` · Sources [`agda/clients/CA29H/`](../../agda/clients/CA29H), [`agda/test/refused/CA29H/`](../../agda/test/refused/CA29H), [`agda/ca29h/`](../../agda/ca29h)

## 1. Answer

**Yes: one selection can stop counting as soon as rank k is known to fit, and its answer stays CA25F's** (`one-shot-is`: every request, all earlier decisions, every fuel and rank, no coverage needed).

There are two bounds, and only one of them pays:

| Bound | What it saves | Effect on time |
| --- | --- | --- |
| **Stop adding** once the rows so far pass k | Paths that needn't be looked at | Rank 0 of 256 crossed paths: 5.8 ms instead of 304. The middle rank: 18 instead of 301 |
| **Cap the numbers** at k + 1 | Bits: for rank 0 the powers of two have 257 bits together instead of 33,153 | None that can be measured with 256 keys |

**The saving depends on the first side having a row.** If some position's first side is empty, all paths that are left must be read to know that. Then stopping early saves the additions, but hardly any visits: 173 ms instead of 245 for rank 0, 223 instead of 256 for the middle one.

**At the last rank and past the end nothing is saved.** Every first side must be counted whole there.

**A second finding, about compiled code.** CA28H's selection makes the first side twice at each open position, once to count it and once to go on with it. This step makes it once. Without any bound that already halves the time where the row is on first sides, from 596 to 304 ms. The definitions are equal, so no theorem shows this.

The definitions and theorems are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

CA28H's index, marks and paths are used as they are. Two things are new:

- **`low c n`** makes the powers of two by doubling and stays at the cap c once it is there. The cap is k + 1 for the rank of the request, and is set once. It is private to this step and doesn't use CA15B's `twice^`.
- **`past k cs`** goes through the paths of the first side with the rank that is left. A path with more rows than that ends it: the row is here. Otherwise the path's rows are subtracted. If the paths run out, what is left is the rank on the other side.

So comparison and subtraction are one walk, and no sum is made. Each bound can be switched off, which gives four selections.

## 3. What is proved

| Statement | Name |
| --- | --- |
| Going path by path gives the same verdict and the same rank that is left as the whole count | `past-is` |
| Once the paths so far have the row, later paths don't change the verdict | `later-unread` |
| The capped powers are the powers, each with the cap | `low-is` |
| For a rank below the cap, capped counts give the same comparison and the same subtraction | `past-cap`, `capped-count` |
| **All four selections are CA25F's `selected`** | `one-shot-is` |
| With coverage they give the k-th success of CA24L's table, or nothing past the end | `one-shot-exact` |
| No capped power is above k + 1, and no rank that is left is above k | `powers-within`, `past-within` |

The last row is a formal bound on the numbers. How many paths are read is counted in compiled code, not proved.

## 4. Controls

Each has its result written by hand, once for all four selections.

| Case | Name |
| --- | --- |
| All ranks of six rows, from 0 to the last, one past the end and 1,000 | `all-ranks` |
| A row whose path skips a requested key | `skipped` |
| A key decided before, a key requested twice, a drawn key that isn't requested | `others` |
| 64 keys: rank 0, around the first change of the result, the last rank, one too many | `wide-ends` |
| The powers for ranks 0, 5 and 16 | `caps` |

**Two wrong bounds,** each with a passing neighbour and a file that Agda must refuse:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| Counts capped at k, not at k + 1. "Exactly k rows" and "more" are then the same | `not-capped-at-rank`, `CapAtRank` | The first side really has at most k rows |
| The first side is taken as soon as its rows reach k | `not-stopped-early`, `StopAtRank` | The row is on the first side anyway |

**Tested by hand, not in CI.** Eight faults were put into copies of `Bounded`, and Agda refused the proofs each time: the cap one too low, only the first path looked at, one row too many counted, nothing subtracted, no cap when choosing the smaller number, no cap when doubling, the old rank kept on the second side, and all paths kept on the first side.

## 5. Compiled

[`agda/ca29h/run.py`](../../agda/ca29h/run.py) compares the program with an account in Python that lists the assignments and follows each one. **22,172 ranks of 4,225 queries agree,** for CA28H's selection and the four of this step. The capped powers agree, too. With the last requested key left out, the five agree with each other at 21,612 ranks. The wrong bounds are noticed at 5,692 and 11,428 ranks.

**What one selection does,** with 256 requested keys, by GHC's own counting. "Crossed" means that the tree draws the last requested keys first, and "matched" that it draws the first ones in order. The ends are those of the search that are read at all.

| Request | Rank | Selection | Ends read | Paths looked at | Path sizes used |
| --- | --- | --- | --- | --- | --- |
| 256 paths, crossed, none fails | 0 | CA28H | 257 | 127,995 | 63,999 |
| | | no bound | 257 | 63,998 | 63,999 |
| | | stops early | **1** | **256** | 256 |
| | the middle | no bound | 257 | 64,254 | 63,999 |
| | | stops early | 257 | 512 | 512 |
| 192 paths, crossed, a quarter of the leaves fail | 0 | no bound | 257 | 48,062 | 47,999 |
| | | stops early | 257 | 47,879 | 256 |

In the first request with rank 0 the search itself stops after one end, because Agda's lists are made on demand in compiled code. In the last one, both of the last two drawn keys can't be 0. So one first side is empty, and that needs every path.

**Bits of the powers of two,** for 256 open keys:

| Rank | Largest, exact | Largest, capped | All, exact | All, capped |
| --- | --- | --- | --- | --- |
| 0 | 257 | 1 | 33,153 | 257 |
| 1,000 | 257 | 10 | 33,153 | 2,525 |
| the middle | 257 | 255 or 256 | 33,153 | 33,150 or 33,152 |

**Times.** Seven rounds after a warm-up, interleaved, a new process each time. Medians in ms for the whole process, 256 keys.

| Request | Rank | CA28H | No bound | Stops early | Capped | Both |
| --- | --- | --- | --- | --- | --- | --- |
| 256 paths, crossed, none fails | 0 | 596 | 304 | 5.8 | 300 | 6.0 |
| | 1,000 | 597 | 327 | 284 | 315 | 276 |
| | the middle | 617 | 301 | 18 | 288 | 18 |
| | the last | 616 | 603 | 563 | 568 | 569 |
| | one too many | 613 | 604 | 580 | 567 | 616 |
| 192 paths, crossed, a quarter fail | 0 | 455 | 245 | 173 | 244 | 179 |
| | 1,000 | 456 | 248 | 207 | 254 | 200 |
| | the middle | 426 | 256 | 223 | 246 | 222 |
| | the last | 426 | 485 | 375 | 467 | 374 |

For 12 paths, and for matched requests of any size here, all selections take 4 to 15 ms, and the bounds make no difference that stands out from the ranges. Capping lowers allocation by at most 3%. Starting and stopping alone take 0.40 ms. The largest live data are 2.62 MB. No run was stopped or skipped. Ranges and allocation are in [`times.txt`](../../agda/ca29h/times.txt), the counts in [`recorded.txt`](../../agda/ca29h/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca29h/raw.csv).

## 6. Limits

- **An empty first side is read to its end.** A certificate that a side isn't empty could save that, and none is made here.
- **For many ranks of one search,** a kept index (CA27G) does the counting once. This step is for one rank alone.
- **Capping might pay with many more keys,** where the powers are long. It wasn't measured beyond 256.
- **The effect on the search itself** rests on lists being made on demand by the compiler. It isn't a theorem.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca29h/run.py record'`, then `measure 7 agda/ca29h/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca29h/run.py` | Passed |
| `agda/caf2/run.sh roots $(cat agda/ca29h/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base b19ded70933e805712f383c5b68402905aaaf960` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

A first timing plan with 768 and 1,024 paths was stopped by hand after two rounds, because one selection took up to 3 s. The plan above has a quarter of the paths, and its counts were recorded again.

**Proved:** section 3, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** counts, times and memory. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Use `one-shot exact bounded` for a single selection.** It is never much slower than CA28H's, and much faster for small ranks in long searches.
2. **Leave the cap out.** It is right, but it doesn't pay.
3. **Change nothing shared.** That CA28H and CA25F make the first side twice may matter to whoever next works on them.

No decision of Tim's is needed for this step to land.
