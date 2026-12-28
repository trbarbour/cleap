# Step CA31C: hunting for a witness, with a limit (28 December)

Source: `doc/TASK-AGDA-CA31.md`, CA31C (PR 1259). Starting commit `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7`, which has CA30B (PR 1212), CA30C (PR 1224) and CA30Q (PR 1248). Report `doc/reports/REPORT-CA31C.md`. New files only, under `agda/clients/CA31C/`, `agda/test/refused/CA31C/` and `agda/ca31c/`, with their lines in `agda/caf3/inventory/CA31C.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed, and nothing of CA31B is used.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA30B's guard-only decision as an oracle on small residual queries | `Hunt.at-once`, from the same two theorems of CA29S; `Look.look-few`, `look-as-CA30B` | Agda; `run.py` |
| A search that gives a witness and can stop after a fixed number of path probes | `Hunt.hunt`, which recurs on the number | Agda |
| Returned witnesses are sound | The type of `Look.look` | Agda; each printed path is checked in `run.py` |
| Budget exhaustion told from absence | `Reply`: `stopped` and `none`; `Look.look-enough` | Agda; refused `StoppedIsNone` |
| A witness missed by the default path | `Controls.missed`, `client-learns` | Agda; `recorded.txt` |
| Incompatible branches | `Controls.no-path`, `no-status` | Agda; refused `NoneIsEnded` |
| `both-after` | `Controls.only-behind`, `neighbours` | Agda; `recorded.txt` |
| Total work compared with just settling the original search | The column "at once" | `recorded.txt`, `measured.txt` |
| Path discovery separate from CA30C's test | `Use.hunted-on` tests no path; the test is a column of its own | `recorded.txt` |
| Decisions, fuel, order, repetitions, status | `Right.settle-hunted-right`, no premise | Agda; `run.py` |
| An independent model, seven interleaved rounds | `hunt` and `meets_all` in `run.py` | `run.py`, `raw.csv` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA31C/{Hunt,Look,Use,Right,Controls}` | Verified core | None |
| `clients/CA31C/Program` | Executable support | `Char`, `String` for requests |
| `ca31c/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA31C/*` | Refused | None |

## Decisions, and what was rejected

**The parts of the tree wait in a line, and the highest one that a probe leaves comes first.** To go back to the last choice first needs no line, but one wrong early choice would hide the path behind all paths below it.

**The small searches start where the path stands,** in the tree of the guard. `some-witness?` itself starts at the root, so each use would walk the path again. `look-as-CA30B` says that the answers agree.

**"There is none" carries its proof.** A mere flag would have needed a second theorem at each use.

**The number of keys that are decided at once is an argument.** The measurements speak for 0.

**The client searches again from the start.** To settle from the report is CA31B, and joining the two is CA31Q.

## Left open

A query that needs three probes or more from the usual guide. An index of the decided keys. A formal bound on the work of one probe.
