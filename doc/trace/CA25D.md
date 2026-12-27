# Step CA25D: a stopped block counted from the solver's store (26 December)

Source: `doc/TASK-AGDA-CA25.md`, CA25D (PR 927). Report `doc/reports/REPORT-CA25D.md`. Starting commit `a5558f9c4fc1f028983c2952829f9404ea8a0f84`. New files only, under `agda/clients/CA25D/`, `agda/test/refused/CA25D/` and `agda/ca25d/`, and `agda/caf3/inventory/CA25D.tsv`. It imports landed modules only: CA12D, CA13H, CA14C, CA15A, CA18D, CA19B, CA20C, CA20D, CA21E, CA23F and the shared core, and `run.py` uses `agda/ca23f/run.py`. Those, `check.sh`, CI and the pin are unchanged. Nothing comes from CA24J or CA24K.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. The length of `solved` without listing rows | `Direct.solutions` | `counts`; the recorded entries: no list, no row |
| R2. The free-component formula, 2^c or 0 | `Direct.free`, `classes`, `power` | `models-free`, `counts`; `components`; `ContradictionCounted` refused |
| R3. The weight of one covered stopped block with CA23F's per-row factor | `Direct.winners` | `block-wins`; `outside`, `unnamed`; `OutsideForgotten` refused |
| R4. Contradictions, disequality cycles, repeated and decided keys, zero positions, an extra open requested key | The controls | `cycles`, `fixed`, `repeated`, `decided-key`, `nowhere`, `outside`; `PositionsCounted` refused |
| R5. Solver starts, and no list of valuations in the compiled answer | `Direct.starts` | `ca25d/run.py`; `wide`; `recorded.txt`, `times.txt` |
| R6. Plans: sound bounds, refinement, separate status (the review) | `Direct.interval`, `reported` | `sound`, `refines`, `sharper`, `splits-paid`, `search-state`; `SplitCounted` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA25D/{Direct,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA25D/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca25d/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA25D/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The components are read off the store, and no graph is built (R2).** CA13H's store defines each position by older ones or leaves it open. The open ones are the components. A second account of the conditions as a graph would need a proof that it agrees with the solver.

**The exponent is counted, and not CA13H's `models` (R1).** `models` has the right value but calls itself twice at each open position. That is as much work as making the rows.

**A contradiction is `nothing`, and not zero classes (R2).** Zero classes means one solution.

**Finished blocks are counted the same way (R6).** So fuel is for splits only, and no part of the numbers lists rows. The status is still that of the search, where the draws cost fuel.
