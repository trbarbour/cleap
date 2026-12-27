# Step CA29J: do at least t rows win (27 December)

Source: `doc/TASK-AGDA-CA29.md`, CA29J (PR 1148). Report `doc/reports/REPORT-CA29J.md`. Starting commit `b19ded70933e805712f383c5b68402905aaaf960`. New files only, under `agda/clients/CA29J/`, `agda/test/refused/CA29J/` and `agda/ca29j/`, and `agda/caf3/inventory/CA29J.tsv`. It imports landed modules only: CA12D (support), CA14C, CA19B, CA20C, CA20D, CA23F, CA25D, CA28F and the shared core. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. Stop when the lower bound reaches t or the upper one drops below t | `Ask.verdict`, `ask` | `traced` (`no-sooner`), `stops-early`; `AllUnitsSpent` refused; `recorded.txt` |
| R2. Otherwise the interval, with the unused units and a state to go on from | `Reply`, `between` | `undecided`, `traced`; engines `o`, `w` |
| R3. Soundness | `Exact.Claims` | `right`; `TopIsMissed` refused; every verdict in `recorded.txt` |
| R4. Decisive replies are stable | `Exact.kept` | `stable`, `no-more-work` |
| R5. One combined allowance after resumption, under a fixed order | `Ask.go-on` | `two-parts`; `resumes`; engines `p`, `q`; `StateForgotten` refused |
| R6. t = 0, equality at the upper end, a search still cut | `Controls` | `none-wanted`, `trivial`, `at-the-top`, `still-cut`, `same-status`; `DecisionEndsSearch` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA29J/{Ask,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA29J/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca29j/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA29J/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The bounds are looked at before each unit, also before the first (R1).** So t = 0 and a target above all rows cost nothing.

**The verdict and the bounds are one type (R2).** An undecided reply has its bounds in the verdict. A decided one has none there, and its state still gives them. A verdict beside two numbers would allow "yes" with bounds that don't say so.

**CA28F's step is used, and not its loop (R1).** `looked` spends all units. `traced` proves that the pieces are the ones that `looked` gives for the units used, so CA28F's theorems about them carry over.

**A decided reply keeps its units and its state (R5).** Then `two-parts` holds without a case for a first part that was decided.

**The status is a function of its own (R6).** It has no unit and no verdict as an argument, so neither can change it.

**No running sum of the bounds.** It would save additions for late decisions and need an invariant of its own. The report measures what it could save.
