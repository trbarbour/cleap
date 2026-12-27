# Report: step CA28F (paying to look into stopped splits)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA28.md` (PR 1037), CA28F · Trace [`doc/trace/CA28F.md`](../trace/CA28F.md) · Base `733a0b44` · Sources [`agda/clients/CA28F/`](../../agda/clients/CA28F), [`agda/test/refused/CA28F/`](../../agda/test/refused/CA28F), [`agda/ca28f/`](../../agda/ca28f)

## 1. Answer

**A caller can now buy narrower bounds without giving the search more fuel.** One unit opens one split that the search stopped at. Its rows are parted by the split's bit. A part that ends at a block is counted exactly, by CA25D's count, and a part that ends at another open split stays between 0 and all its rows.

- **The bounds always hold the final number, and no unit widens them** (`sound`, `refines`). This is proved for every order of opening that depends on the numbers of rows only.
- **The search is untouched.** Its fuel, answers and status are the same for any number of units (`same-status`). Two equal bounds don't turn "cut" into "exhausted".
- **The units needed are known:** one for each split that some row reaches. Then both bounds are the final number (`enough`).

**The order matters for what a few units show, and neither of the two orders tried is always better.** In a balanced plan, opening the leftmost split first shows winners after a few units, and opening the widest first shows none until the last level.

## 2. How it works

The plan is held as a list of pieces: a block with its number of winners, or a closed split with the number of rows that reach it. A unit replaces one closed split by the pieces of its two sides.

| Item | CA25D | Here, after enough units |
| --- | --- | --- |
| Block | 2^c · w | The same |
| Stopped split | 0 to W | Opened: the sum of its two sides |
| Split on a decided key | Free | Free, also inside an opened split |

W is the number of assignments that agree with the decisions on the way.

An order gets the list of the closed splits' numbers of rows and answers with a place. If there is no closed split at that place, the first one is opened, so a wrong order wastes no unit. A unit that finds nothing closed is handed back.

| Module | Content |
| --- | --- |
| `Inspect` | The part that runs: pieces, opening, the orders `leftmost` and `widest`, and the account of the work. No proof |
| `Exact` | The theorems of section 3 |
| `Controls` | Closed cases, and wrong accounts |
| `Program` | What the compiled comparison prints. Not in the verified core |

## 3. What is proved

For every plan, fuel, order and number of units, with no condition:

| Statement | Name |
| --- | --- |
| Without a unit the bounds are CA25D's | `no-unit` |
| The status is that of the bounded search | `same-status` |
| Blocks counted + splits closed + units left = the same sum before looking + the units given | `account-of` |

If the request names the plan's open keys, as in CA25D:

| Statement | Name |
| --- | --- |
| **The final number lies between the bounds** | `sound` |
| **More units in the same order never widen them** | `refines` |
| In any order they lie inside CA25D's | `sharper` |
| **With `to-open` units they are the final number** | `enough` |

`account-of` is the separate account of the solver. Each block is counted once and stays counted, and k units make at most k more pieces.

`refines` compares numbers of units along one order. Two different orders needn't be comparable (section 4).

## 4. Controls

Request x, y, z, and no fuel for the search. Each list gives the bounds after 0, 1, 2 … units.

| Plan | Bounds | Name |
| --- | --- | --- |
| **A root with two contradictory leaves** | 0 to 8, **0 to 0**, 0 to 0. The second unit is handed back, and the search is still cut | `at-root`, `handed-back`, `search-kept` |
| **A split repeated below itself** | 0 to 8, 6 to 6. One unit is enough | `repeated-split` |
| The same with x decided by the caller | 4 to 4 without a unit | `decided-first` |
| **A deep plan with one long side** | 0 to 8, 4 to 8, 6 to 8, 7 to 7. The solver is started 0, 1, 2 and 4 times | `long-side`, `starts-of` |
| Uneven, leftmost first | 0 to 8, 0 to 8, 0 to 6, **1 to 5**, 1 to 1 | `orders` |
| Uneven, widest first | 0 to 8, 0 to 8, 0 to 6, **0 to 2**, 1 to 1 | `orders` |
| Layered, leftmost first | 0 to 8, 0 to 8, 2 to 8, **3 to 7** | `narrow-first` |
| Layered, widest first | 0 to 8, 0 to 8, 2 to 8, **2 to 8** | `narrow-first` |

| Wrong account | Refused file |
| --- | --- |
| Equal bounds end the search | `BoundsEndSearch`: cut, not exhausted |
| A split on a decided key costs a unit | `DecidedCharged`: 1, not 2 |
| The sides are counted without the split's decision | `SidesUnparted`: 12, not 8 |
| The widest split is always the best to open | `WidestIsBest`: 2, not 3 |

Each has an accepted twin. I also put eight faults into copies of `Inspect`: one side not told the bit, the pieces after the opened one lost, a side opened one split too far, 0 for a closed split, a missing place that loses the unit, the units added to the search's fuel, the status taken after the units, and a unit that isn't used up. Agda refuses all eight, the last one because the function no longer ends.

## 5. Compiled

[`agda/ca28f/run.py`](../../agda/ca28f/run.py) compares the program with an account in Python that tries every assignment. **6,410 requests with 0 to 6 units agree** in both orders: bounds, status, blocks counted, splits closed and units left. So do CA25D's answers without units and `to-open`.

- The search leaves a closed split in 2,179 requests, and the units narrow 1,731 of them. For 771 the bounds become one number while the search is still cut.
- With the same units, leftmost first is narrower 107 times and widest first 220 times.
- If the units are given to the search instead, 1,633 requests report another status.

**What one request enters,** by GHC's own counting. The two wide splits lie under a root, and 2^64 rows reach each. The deep plan has 64 splits in a row, each with a block on its right. The full plan has 255 splits and 256 blocks, each block wins for one value of a ninth key, and the request has 512 rows.

| Plan | Order | Units | Bounds | Solver starts | Steps to the split opened | Numbers of rows made |
| --- | --- | ---: | --- | ---: | ---: | ---: |
| Two contradictory blocks | Leftmost | 0 | 0 to 16,384 | 0 | 0 | 1 |
| | | 1 | **0 to 0** | 2 | 3 | 2 |
| Deep | Either | 8 | Within 1/128 of all rows | 8 | 31 | 9 |
| | Either | 64 | One number | 65 | 255 | 65 |
| | CA25D with 64 units of fuel | | One number | 65 | | 130 |
| Two wide splits | Leftmost | 3 | One number | 4 | 17 | 4 |
| | Widest | 3 | One number | 4 | 17 | 12 |
| Full | Leftmost | 32 | **28 to 484** | 28 | 1,531 | 33 |
| | Widest | 32 | **0 to 512** | 0 | 1,337 | 248 |
| | Leftmost | 255 | One number | 256 | 127,229 | 256 |
| | Widest | 255 | One number | 256 | 87,125 | 1,272 |

**The numbers of rows are compared as machine numbers.** They grow as 2 to the number of open keys, so a comparison that counts down would not end for the two wide splits. The first version of `widest` did that, and Codex found it in review. The control `large-places` has such numbers now.

**A block is never counted twice.** Finding the place walks over the pieces before it, which is quadratic in the units for a balanced plan.

**Times** in milliseconds for five equal requests in one new process: median (least to most) of seven rounds. A process without a request takes 3.79 (3.63 to 4.23).

| Plan | Way | Units | Time | Allocated |
| --- | --- | ---: | ---: | ---: |
| Two contradictory blocks | Leftmost | 0 | 4.23 (4.01 to 5.17) | 0.78 MB |
| | | 1 | 4.66 (4.48 to 4.85) | 1.4 MB |
| Deep | Leftmost | 0 | 7.18 (6.96 to 7.34) | 3.1 MB |
| | | 8 | 21.5 (21.3 to 21.7) | 3.7 MB |
| | | 64 | 121 (120 to 124) | 7.8 MB |
| | CA25D, 64 units of fuel | | 127 (126 to 127) | 8.4 MB |
| Two wide splits | Leftmost | 3 | 11.7 (11.4 to 12.0) | 1.5 MB |
| | Widest | 3 | 15.4 (15.2 to 16.7) | 1.6 MB |
| Full | Leftmost | 32 | 7.82 (7.58 to 9.50) | 8.8 MB |
| | Widest | 32 | 8.22 (8.01 to 8.34) | 9.3 MB |
| | Leftmost | 255 | 13.6 (13.4 to 14.1) | 23.6 MB |
| | Widest | 255 | 17.7 (17.4 to 18.3) | 29.6 MB |
| | CA25D, 8 units of fuel | | 12.4 (11.9 to 13.2) | 12.7 MB |

Opening everything costs about what CA25D costs with fuel for all splits: 5% less in the deep plan, 9% more in the full one with leftmost first. The deep plan is slow in both, because its many keys are looked for in lists of decisions. The live data stays below 0.33 MB (`times.txt`, all rounds in `raw.csv`). Four processors, with my other jobs paused, and a load of 3.72 from them just before the start.

## 6. Limits

- **The request must name the block's open keys**, as in CA25D. Otherwise the numbers are too high.
- **A unit isn't a fixed amount of work.** It is one split and at most two solver starts, but a start costs what the block's store costs. A caller that needs a limit on that must count the blocks' sizes too.
- One unit may change nothing: if both sides end at closed splits, the bounds stay.
- An order sees the numbers of rows only, and not the plan below a closed split. The better order depends on the plan.
- To choose feasible prefixes inside a block is CA26T's subject and isn't done here.

**Recommendation:** leftmost first, if one order must be chosen. It makes the fewest numbers of rows, and on a balanced plan it shows winners early. For plans with sides of very different size, a caller can pass `widest` or an order of its own, and the proofs hold for it. Nothing is changed in the shared code.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=733a0b44388a09675337d61efdf6c5faa5c8f197 agda/scripts/check.sh` | Passed, all eleven parts, run a few at a time in about 95 minutes beside other work. Part `studies3` was run twice: the first run was stopped when the machine ran out of memory in a landed module. The four refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca28f/roots.txt)` | Passed. The three modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca28f/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the entries. **Measured:** the times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.
