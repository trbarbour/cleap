# Step CA28F: paying to look into stopped splits (27 December)

Source: `doc/TASK-AGDA-CA28.md`, CA28F (PR 1037). Report `doc/reports/REPORT-CA28F.md`. Starting commit `733a0b44388a09675337d61efdf6c5faa5c8f197`. New files only, under `agda/clients/CA28F/`, `agda/test/refused/CA28F/` and `agda/ca28f/`, and `agda/caf3/inventory/CA28F.tsv`. It imports landed modules only: CA12D, CA14C, CA19B, CA20C, CA20D, CA23F, CA25D and the shared core, and `run.py` uses `agda/ca23f/run.py`. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. A separate, explicit allowance for looking into stopped splits | `Inspect.looked`, `interval`, `reported` | `no-unit`; `account-of` |
| R2. One unit opens one split that wasn't opened, and parts its assignments by its decision | `Inspect.opened`, `open-at` | `sound`, `account-of`; `too-many`; `SidesUnparted` refused |
| R3. The search's fuel, answers and status stay | `Inspect.reported` | `same-status`; `search-kept`, `as-fuel`; `BoundsEndSearch` refused |
| R4. The bounds hold the final number | `Exact.sound` | The same, and `enough`; `ca28f/run.py` |
| R5. They never widen along a fixed schedule | `Exact.refines`, for every `Order` | The same, and `sharper`; `orders`, `narrow-first`; `WidestIsBest` refused |
| R6. No allowance, two contradictory leaves, a repeated decided split, a deep unbalanced plan | The controls | `at-root`, `handed-back`, `repeated-split`, `decided-first`, `long-side`; `DecidedCharged` refused |
| R7. Block solves in an account of their own | `Inspect.solves` | `account-of`; `starts-of`; `recorded.txt` |
| R8. Feasible prefixes are left to CA26T | Not in this step | Nothing of CA26T is imported |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA28F/{Inspect,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA28F/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca28f/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA28F/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The order is an argument, and the proofs hold for each (R5).** A fixed order would be simpler, but the controls show that no order of the two tried is always better. The order sees only the numbers of rows, so it can't look into a split that nobody paid for.

**A list of pieces, and not a second pass over the plan (R2, R7).** Opening replaces one piece. The blocks that were counted stay in the list with their numbers, so none is solved again. A pass over the plan with a larger allowance would solve them once more for each allowance.

**A place that isn't there means the first closed split (R1).** The other choice was a proof that the place is there. That would be asked of every caller's order. This way no unit is lost for any order.

**Units that find nothing closed are handed back (R1).** So `account-of` is an equation and not a bound.

**Numbers of rows are compared with `Agda.Builtin.Nat`'s `_<_` (R5).** The compiled program and the checker then compare machine numbers. No theorem depends on what an order answers.

**The units aren't added to the search's fuel (R3).** The search would then find answers that nobody paid it for, and its status would change. The compiled comparison notices this at 1,633 requests.
