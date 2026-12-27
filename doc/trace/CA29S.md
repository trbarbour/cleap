# Step CA29S: when a repeated key does no harm (27 December)

Source: `doc/TASK-AGDA-CA29.md`, CA29S (PR 1148). Starting commit `49c4b2cda1e87a60350721feee195a0e01d9600d`, which has CA28C and CA28O (PRs 1146 and 1144). Report `doc/reports/REPORT-CA29S.md`. New files only, under `agda/clients/CA29S/`, `agda/test/refused/CA29S/` and `agda/ca29s/`, with their lines in `agda/caf3/inventory/CA29S.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A witness that every remaining evidence key occurs on a consistent path, in place of the prohibition on repeated keys | `Meet.Witness`, `witness-paid`, `through-witness`; `Right.ask-right` | Agda; `run.py` |
| Target `weighed` first | `Weighed.weighed-witness`, `weighed-right`, for all arguments and decisions | Agda; `run.py` |
| Preserve the residual query after earlier decisions | `Use.ask-certified` on `CA28O.Preset`; `Right.ask-right` for all `δ` | Agda; `run.py` |
| Refuse conflicting repeated choices | `Controls.conflict`, `no-way`; `test/refused/CA29S/Crossed` | Agda |
| Refuse a hidden key needed in another draw | `Controls.hidden`, `no-way-before`, `must-agree`; `test/refused/CA29S/Hidden`, `Disagrees` | Agda |
| A counterexample where the intended generalisation fails | `Controls.no-way`, `still-no-way`, `no-way-before`; the converse in `Exact.cut-path` | Agda; every path tried in `run.py` |
| A smallest negative control and a passing neighbour | Three refused files, each with `neighbour` | Agda |
| An independent model, inner work, seven interleaved rounds | Paths followed in Python; GHC's counts | `recorded.txt`, `measured.txt`, `raw.csv` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA29S/{Meet,Exact,Use,Right,Weighed,Queries,Controls}` | Verified core | None |
| `clients/CA29S/Program` | Executable support | `Char`, `String` for requests |
| `ca29s/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA29S/*` | Refused | None |

## Decisions, and what was rejected

**The witness is about the whole sum, and not about each number.** A condition for each number would refuse a key that is hidden in one and met in another.

**It is one assignment of bits to keys, not a path for each number.** So a key has the same bit wherever it comes, and nothing has to be said about conflicts.

**A number that fails ends the path.** What the path met before the failure still counts, because the search pays for it.

**It says nothing about the answer behind the guard.** A key that is asked for only there depends on what the target is. This is the gap in the converse.

**The client is CA28O's with another condition.** Its search and its evidence are used as they are.

## Left open

Whether a query exists that is cut without a witness, and a general rule for numbers computed from earlier draws.
