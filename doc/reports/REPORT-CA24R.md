# Report: step CA24R (one question per block against one per prefix)

26 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA24.md` (PR 866), CA24R · Trace [`doc/trace/CA24R.md`](../trace/CA24R.md) · Base `2a9d1556` (a main that contains CA23F, PR 880) · Sources [`agda/clients/CA24R/`](../../agda/clients/CA24R), [`agda/test/refused/CA24R/`](../../agda/test/refused/CA24R), [`agda/ca24r/`](../../agda/ca24r)

## 1. Answer

**Each way is the better one at one end.** Both say how many assignments win in the end, before a bounded search is done. For every covered plan and every fuel:

| | CA23F, one question per stopped block | CA22I, one question per paid prefix |
| --- | --- | --- |
| Lower number | **Never less than CA22I's** (`lower-end`) | |
| Upper number | | **Never more than CA23F's** (`upper-end`) |
| Solver starts for a block with p units paid | 1 (`block-starts`) | 2^p (`prefix-starts`) |

**Neither interval contains the other in general.** The smallest case is a block that draws x and y and wants x, with one unit paid: CA23F says 1 to 4, CA22I says 0 to 2, and 2 win (`crossed`).

**CA22I's interval is never strictly inside CA23F's:** if it lies inside, the two are equal (`prefix-inside`). CA23F's lies inside CA22I's exactly where the upper numbers agree (`block-inside`), for instance as long as nothing of a block is paid.

**The two better ends together are sound** (`between`), at the prefixes' price.

**In compiled code the price is large.** For a block of 12 keys with 11 paid, CA22I starts the solver 2,048 times and CA23F once. Five such requests take 169 to 185 ms against 4 ms, and 3.7 ms of each is starting the process.

## 2. Why

- CA23F asks whether the whole block has a solution. One solution is one sure win, whatever is paid. But a "yes" says nothing about a prefix, so the upper number stays at all rows.
- CA22I asks each paid prefix. A "no" takes that prefix's rows off the upper number. But a "yes" isn't counted as a win, so a stopped block gives 0 below.

**A block whose prefixes lower the upper number has a winner, and this raises CA23F's lower number.** That is why the second containment is only possible as equality (`same-lower`).

| Module | Content |
| --- | --- |
| `Both` | Both intervals, the better ends together, and what each one asks. No proof |
| `Compare` | The theorems |
| `Controls` | Closed cases, and a census of small blocks |
| `Program` | What the compiled comparison prints. Not in the verified core |

## 3. What is proved

For every plan, fuel, request and earlier decisions, if the request names the plan's open keys:

| Statement | Name |
| --- | --- |
| **CA22I's lower number is at most CA23F's, and its upper number, too** | `lower-end`, `upper-end` |
| CA23F's interval lies in CA22I's if the upper numbers agree | `block-inside` |
| **CA22I's lies in CA23F's only if both are equal** | `prefix-inside` |
| **The final number is between CA23F's lower and CA22I's upper number**, and this interval lies in both | `between`, `in-both` |
| Both studies mean the same final number | `same-final` |

For single blocks, and without a request for the starts:

| Statement | Name |
| --- | --- |
| With nothing paid, CA23F's interval lies in CA22I's | `inside-unpaid` |
| So it does for a stopped block with one open key | `one-open-key` |
| A stopped block with p paid units: 1 start against 2^p | `block-starts`, `prefix-starts` |
| A finished block: none in either way | `no-starts` |
| For a plan CA23F never starts the solver more often | `fewer-starts` |
| The number of starts for the blocks is the one that CA23F reports | `as-asked` |

So a case with neither containment needs a block with two open keys and a paid unit. `crossed` has just that, and one guard.

## 4. Controls

Request x, y. The block draws x and y.

| Guards | Paid | CA23F | CA22I | Final | Name |
| --- | ---: | --- | --- | ---: | --- |
| **x is true** | 1 | 1 to 4 | 0 to 2 | 2 | `crossed` |
| Both are true | 1 | 1 to 4 | 0 to 2 | 1 | `one-winner` |
| **x equals y (two winners, one below each prefix)** | 1 | 1 to 4 | 0 to 4 | 2 | `two-winners` |
| x is true | 0 | 1 to 4 | 0 to 4 | 2 | `nothing-paid` |
| No row passes | 0 or 1 | 0 to 0 | 0 to 0 | 0 | `nothing-paid` |
| x is true | 2 | 2 to 2 | 2 to 2 | 2 | `nothing-paid` |
| x is true, x was decided true | 0 | 1 to 2 | 0 to 2 | 2 | `preset` |

**All 1,057 lists of at most two guards** on two positions (`census`):

| Keys, paid | Equal | CA23F's inside | CA22I's strictly inside | Neither |
| --- | ---: | ---: | ---: | ---: |
| x, y; 0 | 426 | 631 | 0 | 0 |
| x, y; 1 | 426 | 239 | 0 | 392 |
| x, y; 2 | 1,057 | 0 | 0 | 0 |
| x, x; 0 | 584 | 473 | 0 | 0 |
| x, x; 1 | 1,057 | 0 | 0 | 0 |

| Wrong account | Refused file |
| --- | --- |
| The block's upper number is as good as the prefixes' | `BlockUpperTaken`: 4, not 2 |
| The prefixes' lower number is as good as the block's | `PrefixLowerTaken`: 0, not 1 |
| CA22I's interval is the better one at both ends | `CrossedInside`: 0, not 1 |
| The prefixes share one start | `OneStartForPrefixes`: 2, not 1 |

Each has an accepted twin. I also put six faults into copies of `Both`: the wrong end taken from each interval, finished blocks asked, no start counted for a "no", only the first prefix counted, one side of a split left out, and won ends asked. Agda refuses the proofs for each.

## 5. Compiled

[`agda/ca24r/run.py`](../../agda/ca24r/run.py) compares both programs with an account in Python that tries every assignment below every prefix. **21,906 requests agree** in both intervals, the better ends, and the starts and rows by `Both`'s account. In 20,081 the intervals are equal, in 1,697 CA23F's lies inside, and in 128 neither does. All the orders of section 3 hold in each request, and CA23F never forces more rows. This last order is tested only.

**What one request enters,** by GHC's own counting. One block of 12 keys, all 12 requested, and the same request to both:

| Block | Paid | CA23F: answer | Starts | Rows | CA22I: answer | Starts | Rows |
| --- | ---: | --- | ---: | ---: | --- | ---: | ---: |
| Every row wins | 0 | 1 to 4,096 | 1 | 12 | 0 to 4,096 | 1 | 12 |
| | 6 | 1 to 4,096 | 1 | 12 | 0 to 4,096 | 64 | 768 |
| | 11 | 1 to 4,096 | 1 | 12 | 0 to 4,096 | 2,048 | 24,576 |
| **Two rows win** | 3 | 1 to 4,096 | 1 | 12 | 0 to 1,024 | 8 | 24 |
| | 6 | 1 to 4,096 | 1 | 12 | 0 to 128 | 64 | 24 |
| | 11 | 1 to 4,096 | 1 | 12 | **0 to 4** | 2,048 | 24 |
| The first six bits are true (64 win) | 6 | 1 to 4,096 | 1 | 12 | **0 to 64** | 64 | 12 |
| | 11 | 1 to 4,096 | 1 | 12 | 0 to 64 | 2,048 | 384 |
| No row wins | 6 | 0 to 0 | 1 | 0 | 0 to 0 | 64 | 0 |

Rows are the steps of building them, 12 for a whole row, also if only a part is built. CA22I draws the paid part, too: 127 draws at 6 units, 4,095 at 11. The starts are those of `Both`'s account in all 40 rows of both engines (`recorded.txt`).

**Times** in milliseconds for five equal requests in one new process: median (least to most) of seven rounds. A process without a request takes 3.65 (3.34 to 3.84).

| Block | Paid | CA23F | CA22I | Better ends together |
| --- | ---: | ---: | ---: | ---: |
| Every row wins | 3 | 3.61 (3.41 to 4.16) | 4.34 (4.04 to 4.54) | 4.36 (4.13 to 4.47) |
| | 6 | 3.67 (3.48 to 4.02) | 8.69 (8.45 to 9.51) | 8.94 (8.29 to 10.04) |
| | 11 | 3.86 (3.48 to 4.77) | 185.35 (184.48 to 189.20) | 184.98 (182.83 to 186.31) |
| Two rows win | 3 | 4.17 (3.95 to 4.27) | 4.46 (4.22 to 5.21) | 4.54 (4.37 to 4.94) |
| | 6 | 3.90 (3.51 to 4.41) | 8.62 (8.25 to 9.22) | 8.94 (8.34 to 9.09) |
| | 11 | 3.77 (3.64 to 4.05) | 176.17 (175.35 to 177.63) | 174.37 (173.06 to 176.03) |
| No row wins | 11 | 3.99 (3.55 to 4.42) | 179.31 (176.24 to 186.00) | 175.79 (174.04 to 185.88) |

At 0 and 3 units the ranges overlap or nearly do. CA23F's own time is within the spread of starting the process, so I give no ratio. Allocation for the five requests: 0.35 to 0.74 MB for CA23F at any paid part, and 570 to 638 MB for CA22I at 11 units (`times.txt`, all rounds in `raw.csv`). The machine had four processors. My three other jobs were paused, and the load of 1.79 is what was left of their average.

## 6. Limits

- **Coverage has to be supplied,** as in both studies.
- **The better ends meet only when no block that can win is stopped.** With one unit missing they are still 1 to 4 where two rows win.
- The prefixes are worth their price only where a guard fails early on the paid keys. Where every prefix can win they add nothing.
- Stopped splits get 0 to all rows in both ways.
- Finding the prefixes that fail doesn't need one solver start each. A solver that keeps its store along the draws could do it. That isn't studied here.

**Recommendation:** ask once per block by default. Add the prefixes' upper number only for few paid units, up to about 6 in these blocks, and only if a caller needs an upper number. Nothing is proposed for the shared code.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=2a9d15560edbf60bb5c49e509014c502e6a09657 agda/scripts/check.sh` | Passed, all eight parts, in about 53 minutes. The four refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca24r/roots.txt)` | Passed. The three modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca24r/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the entries. **Measured:** the times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.
