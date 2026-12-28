# Report: step CA31F (what one block in another says of further pairs)

28 December 2026 · Claude for Timothy Barbour · Brief: CA31F in `doc/TASK-AGDA-CA31.md` (PR 1259) · Builds on [CA30F](REPORT-CA30F.md) and [CA30R](REPORT-CA30R.md) · Trace [`doc/trace/CA31F.md`](../trace/CA31F.md) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` · Sources [`agda/clients/CA31F/`](../../agda/clients/CA31F), [`agda/test/refused/CA31F/`](../../agda/test/refused/CA31F), [`agda/ca31f/`](../../agda/ca31f)

## 1. Answer

**If a solved pair shows that x lies in y, the ledger now learns something about every third block z.** Many pairs then need no solve. The limits stay safe, for every sweep and every number of solves (`union-around`).

| 40 blocks, all solves allowed | Solves without a sweep | With the near sweep |
| --- | --- | --- |
| Two different images | 780 | **58** |
| Eight different images | 780 | **172** |
| Two chains that share nothing | 780 | **400** |
| One chain | 39 | 39 |
| A path (equal sizes, none in another) | 780 | 780 |

The limits in the end are the same.

**It only pays if a solve is costly.** The sweep isn't free, and small blocks are solved in some hundredths of a millisecond. The two images take 44 ms instead of 30 with 8 names, and 58 ms instead of 148 with 24 names.

## 2. The rule

If x lies in y, then what x shares with z, y shares too. So for each z:

| Pair | Learns | From |
| --- | --- | --- |
| y and z | A low number at least as high | x and z |
| x and z | A high number at most as high | y and z |

**Nothing goes the other way.** A pair that shares nothing has the high number 0, and that goes down to every block inside y by the same rule.

**That x lies in y is read off the ledger:** the low number of x and y is x's own number. Equal sizes alone say nothing.

**A triple needs no rule.** CA30R already says of x, y and z what x and z share for certain, if x lies in y (`triple-follows`). The high number of a triple is never above that of its pairs.

**Two sweeps,** both a finite list of tries, so they end:

- **Near:** after a pair a and b is solved, each of the two with every other block, once. That is 4n + 2 tries for n blocks.
- **Over all pairs:** all n² of them, until nothing is left to do, and at most as often as is allowed.

A try changes the ledger only if it tells something new.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **Any list of tries keeps a right ledger right** | `any-tries`, `passed-on-right` |
| **The number is between the limits, for every sweep and every number of solves** | `union-around`, `run-good` |
| A sweep never makes a low number smaller or a high one larger | `narrows` |
| **If the last test over all pairs finds nothing, the ledger is closed under the rule** | `calm-closed` |
| A triple follows from CA30R's own estimate | `triple-follows` |
| Without a sweep the run is CA30R's | `same-as-CA30R` |

The first two hold for any members that each show finitely many things, and for CA27F's blocks. The others hold for any numbers.

**Not proved:** that the near sweep always leaves a closed ledger, and that a sweep never costs a solve. Section 5 found no exception.

## 4. Controls

| Blocks | After two solves | Name |
| --- | --- | --- |
| A chain: 1 row in 2 rows in all 4 | The third pair is known, 1. Without a sweep it is 0 to 1 | `chain-follows` |
| A row in x, and x shares nothing with the third | The third pair is known, 0 | `disjoint-follows` |
| x, h, and x different from h: equal sizes, none in another | The ledger is the same as without a sweep | `same-size` |
| x, not x, and x again | Two solves instead of three | `two-images` |

**Wrong on purpose:**

| Wrong | What happens | Name |
| --- | --- | --- |
| Passed on from the larger block to the one inside | A pair that shares nothing gets the low number 1 | `way-fails`, refused `OtherWay` |
| Equal size taken for containment | Limits 3 to 2, and the number is 3 | `size-fails`, refused `SameSize` |

Each has a right neighbour next to it.

## 5. Compared with exhaustive counts

[`run.py`](../../agda/ca31f/run.py) lists the rows of each block. **CA30R's 5,197 families of up to six blocks agree, each with every allowance and three rules:** no sweep, near, and over all pairs at most four times. Every low and high number was checked too, and closure was worked out independently.

| | No sweep | Near | Over all pairs |
| --- | --- | --- | --- |
| Solves, all families together | 8,169 | 7,821 | 7,821 |
| Families whose ledger is closed in the end | 1,677 | 5,197 | 5,197 |
| Difference of the limits, over all 44,010 allowances | 22,192 | 21,734 | |

- 184 families need fewer solves with a sweep, none needs more.
- The two sweeps end with the same limits and solves in all families.
- For 6 of the 44,010 allowances the limits are wider with the near sweep. A sweep can change the order of the questions and the plan, and both limits stay safe.

## 6. Counted and measured

40 blocks. Counts are GHC's, times are the median of seven rounds in ms for the whole process. "Tries" are the ordered pairs a sweep or its last test looked at.

| Blocks | Sweep | Solves | Tries | That told something | ms |
| --- | --- | --- | --- | --- | --- |
| Two images, 24 names | None | 780 | 0 | 0 | 148 |
| | Near | 58 | 9,396 | 248 | **58** |
| | All pairs | 58 | 186,432 | 590 | 182 |
| Two images, 8 names | None | 780 | 0 | 0 | **30** |
| | Near | 58 | 9,396 | 248 | 44 |
| Eight images, 8 names | None | 780 | 0 | 0 | **30** |
| | Near | 172 | 27,864 | 341 | 71 |
| Two chains | None | 780 | 0 | 0 | **50** |
| | Near | 400 | 64,800 | 246 | 97 |
| Path | None | 780 | 0 | 0 | **158** |
| | Near | 780 | 126,360 | 0 | 200 |
| | All pairs | 780 | 1,248,000 | 0 | 479 |

**With a small allowance the sweep makes the limits closer.** 78 solves for the two chains give 16,777,216 to 16,842,736, and without a sweep 16,515,088 to 17,039,344. The number is 16,777,216. For the eight images the lower limit is 1,024 instead of 512.

**Where it starts to pay, estimated from this table:** the near sweep costs 0.05 to 0.17 ms for each solve it saves, with 40 blocks. In the path, where nothing is found, it adds a quarter to the time.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.62 ms. Live data rise from at most 1.8 MB to at most 5.6 MB. Limits of 60 s and 2 GB weren't reached. Every output was compared, and checked against a number worked out by hand. CA30R's own run was timed as well, and its ranges overlap those of "no sweep". Ranges and the families of 10 and 20 are in [`times.txt`](../../agda/ca31f/times.txt), counts in [`recorded.txt`](../../agda/ca31f/recorded.txt), samples in [`raw.csv`](../../agda/ca31f/raw.csv).

## 7. Limits

- **The ledger is CA30R's,** nested pairs that are walked from the newest block. A look costs more for older blocks, and a try that tells something changes two rows and two columns.
- **The order of questions is CA30R's.** It doesn't ask first for the pairs that would tell most.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca31f/run.py check'`, and `measure 7 agda/ca31f/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca31f/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca31f/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory`, `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Use the near sweep where solves are costly and blocks are likely to lie in each other.** Otherwise leave it out.
2. **Don't use the sweep over all pairs in a run.** It saved no more, and is slower. It remains as the check that a ledger is closed.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
