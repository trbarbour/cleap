# Step CA32I: a saved place that carries its plan (28 December)

Source: `doc/TASK-AGDA-CA32.md`, CA32I (PR 1315). Report `doc/reports/REPORT-CA32I.md`. Starting commit `be9e3a710e05983cd126d2d6187236abf04083e6`. New files only, under `agda/clients/CA32I/`, `agda/test/refused/CA32I/` and `agda/ca32i/`, and `agda/caf3/inventory/CA32I.tsv`. The step imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. A small first-order plan language with a fixed interpreter | `Saved.Code`, `meaning` | Its type; `goes-on`; engines `r`, `z` against tables of rows |
| R2. Plan code, initial decisions, fuel and place in CA31I's slip | `Saved.Saved`, `format` | `fork-right`, `texts` |
| R3. Decode after encode | `Codec`, with its proofs as fields; `encode`, `decode` | `decoded`, `only-its-text` |
| R4. Rejection on request mismatch | `restore`, `compared` | `another-version`, `another-plan`, `another-run`; `others` |
| R5. Reachable continuation after restoration | `restore`, by CA31I's `admit` and `back` | `own`, `reachable` |
| R6. Comparison across fresh processes | `run.py`: one process writes, a new one goes on | `recorded.txt`, `times.txt` |
| R7. Truncated input refused | `alone`, `if-written` | `cut-off`, `continued`; `damaged`; `CutOff` refused |
| R8. A changed plan with the same first row refused | `same-plan` | `seen` beside `unseen`; `ChangedPlan` refused; engine `x` |
| R9. A valid alternate place is no proof of the history | Said in `Right` and in the report | `accepted-anyway`; `History` refused; 619 places of other answers |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA32I/{Codec,Saved,Right,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA32I/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca32i/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA32I/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**A block lists terms and not a function (R1).** That is the one part of CA19B's plan that isn't data. Terms are typed by the width of the row, so no reader has to test a position at every use.

**Formats carry their proofs (R3).** With reading, writing and the proof in one record, putting two together gives the proof for both. The alternative, one large reader with one large proof, would have to be done again for each change.

**The size stands in front of the plan (R1, R3).** Agda needs a bound for reading a tree. The length of the text would do as well, but needs a further law for each format.

**Read leniently, then write again and compare (R7).** CA22B's way. It leaves one spelling without a proof about leading zeros.

**The caller brings its own request (R4).** A process that has only the text could take the plan from there. Then nothing would be compared, so `restore` doesn't offer it.

**Plans are compared by their numbers (R8).** The formats give at once that equal numbers mean equal plans.

**No digest (R9).** It would show that a text was changed, not who had read what, and needs a trusted function.
