# Step CA31Q: a few probes, then settling from the report (28 December)

Source: `doc/TASK-AGDA-CA31.md`, CA31Q (PR 1259). Starting commit `2856fe775754747092d1dd45cd5fca91e313e60b`, which has CA31B (PR 1264) and CA31C (PR 1282). Report `doc/reports/REPORT-CA31Q.md`. New files only, under `agda/clients/CA31Q/`, `agda/test/refused/CA31Q/` and `agda/ca31q/`, with their lines in `agda/caf3/inventory/CA31Q.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Witness discovery is bounded and comes before reusable settlement | `Join.joined-on`; `Bound.hunt-low`, `at-most-added` | Agda; `run.py` |
| The same reply with zero probes and arbitrary budgets | `Right.ask-joined-right`, `same-reply`, `no-probe` | Agda; `run.py` |
| Total cost compared with immediate settlement | The column "at once"; `Controls.wins`, `loses` | `recorded.txt`, `measured.txt` |
| A case where probing loses | `Controls.loses`; "dependent, up to 2, no path" | Agda; refused `ProbesAreFree`; `measured.txt` |
| Decisions, fuel, order, repetitions, status | `Right.ask-joined-right`, no premise | Agda; `run.py` |
| A smallest negative control and a passing neighbour | Two refused files, each with `neighbour` | Agda |
| An independent model, seven interleaved rounds | The accounts of CA30Q and CA31C | `run.py`, `raw.csv` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA31Q/{Join,Right,Bound,Desk,Controls}` | Verified core | None |
| `clients/CA31Q/Program` | Executable support | `Char`, `String` for requests |
| `ca31q/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA31Q/*` | Refused | None |

## Decisions, and what was rejected

**The result of the hunt is given to CA31B's function as a tested path,** with "a path was found" as the proposition. A new function for the status would have repeated CA31B's cases.

**The proof uses CA31C's client only as a statement.** `Right.as-parts` says that the outcome is what that client tells, or else what the report settles.

**The bound is the height of the guard's tree for each probe.** The price, the number of open keys, would be too small: a path may meet a decided key again, and the hunt passes it again.

**The number of probes is the user's.** A default is proposed in the report and set nowhere.

## Left open

A query whose path needs three probes or more. An index of the decided keys in the hunt.
