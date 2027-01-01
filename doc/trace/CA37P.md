# Step CA37P: a caller with targets and initial answers (31 December)

Source: `doc/TASK-AGDA-CA37.md`, CA37P (PR 1637). Starting commit `d9903a84b871aaf2d4d1d959928b16f54725d6b1` (PR 1632). Report `doc/reports/REPORT-CA37P.md`. New files only, under `agda/clients/CA37P/`, `agda/test/refused/CA37P/` and `agda/ca37p/`, with their lines in `agda/caf3/inventory/CA37P.tsv`. `CA19F.GivenAmount`, `CA36P.Caller`, the installed client and all shared files are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| One source-level workload whose caller supplies targets and answers | `Order.with-fee`, `maybe-fee`, lifted and certified by the generator; `Till` | `Laws.with-fee-is`, `maybe-fee-is` |
| CA36P exercised | `Till.typed`, `added`, `early` call `CA36P.Caller.ask-after` | `Laws.typed-right`, `added-right` |
| Supplied numeral, computed expression, a choice settled by decisions | `typed`; `added` and `added-computed`; `early`, `late`, `late-computed` | `Laws`; `Controls`, section 1; `recorded.txt` |
| Whether evidence after the decisions justifies a new route | `Route.ask-settled`; report, sections 1 and 8: not for this caller | `Laws.early-is-late`; `recorded.txt`, `times.txt` |
| Key law | The keys of the draws after the decisions | `CA36P.Right.list-if`, used in `Right.settled-right`; `Controls.few-keys` |
| Outcome law | | `Right.settled-guard`, `settled-right`, `as-before`; `Laws.late-right` |
| The fallback retained | `computed`, `open-fee` | `Right.settled-right`; `Laws.open-is`; `Controls.still-open` |
| Generated calls compared | `run.py`, `counted` | `recorded.txt` |
| Full costs, evidence included | `run.py`, `measure`; the proofs are never entered | `times.txt`, `live.txt`; `recorded.txt` |
| The smallest useful interface, and a reason to defer | Report, section 8 | |
| Smallest negative control with a passing neighbour | `OtherBranch`, `StillOpen`, `TooEarly` | Agda refuses them |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA37P/{Order,Route,Right,Till,Laws,Controls}` | Verified core | None |
| `clients/CA37P/Program` | Executable support | `Char`, `String` for requests |
| `ca37p/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA37P/*` | Refused | None |

## Decisions, and what was rejected

**The caller uses `bundle`'s offer with the amount as argument.** The generator makes no route for the two source programs. A generator that looks through a call for its test is another study.

**The evidence is an equation about the amount after the decisions.** A decision procedure that reads the settled amount would walk along it, which is the cost that the evidence avoids.

**The new route isn't proposed for use.** The caller that builds the choice also knows its place, so it can apply the answer itself, and `early-is-late` shows that nothing is lost.

**The route has no reply at once.** The settled outcome is enough to answer the question of the brief.

**Fuel for the timings covers every question of the draws.** With too little fuel the ordinary search is cut on its longest path, and the solver can't skip branches. A first measurement had that fault for x up to 100, and was replaced.

## Left open

Nothing for this step. Whether `CA19F.GivenAmount` should take answers stays deferred, and is Tim's decision.
