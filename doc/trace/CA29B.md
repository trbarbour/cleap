# Step CA29B: a handle for the improved client (27 December)

Source: `doc/TASK-AGDA-CA29.md`, CA29B (PR 1148). Starting commit `b19ded70933e805712f383c5b68402905aaaf960`, which has `CA19F.Improved` (PR 1136) and CA26P (PR 1139). Report `doc/reports/REPORT-CA29B.md`. New files only, under `agda/clients/CA29B/`, `agda/test/refused/CA29B/` and `agda/ca29b/`, with their lines in `agda/caf3/inventory/CA29B.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA26P's typed handle for the installed `CA19F.Improved` | `Session.Handle` with a `Policy`, `open-session`, `adopt` | Agda |
| Agreement with that client for arbitrary quick and final histories | `Right.same-replies` | Agda; `run.py` |
| A case where the default quick reply would be unknown | `Controls.default-unknown`, `improved-known` | Agda; `run.py` |
| The original quick verdict preserved after settlement | `Right.quick-stays` | Agda; `run.py` |
| Report constructions counted for final-first, quick-first, repeated reads and discarded handles | GHC's count of `CA22O.Use.made-with` | `recorded.txt` |
| Retained frontiers counted for these | Records of skipped subtrees in GHC's heap profile; live memory; the control `Controls.keep-apart` | `measured.txt`, `raw.csv` |
| Cross-policy reuse rejected even when final answers coincide | The policy in the type; `Right.final-coincides`; three refused files | Agda |
| A smallest negative control and a passing neighbour | Four refused files, each with `accepted` | Agda |
| An independent model, inner work, seven interleaved rounds | The accounts of CA27O and CA24P; GHC's counts against a prediction | `run.py` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA29B/{Session,Right,Controls}` | Verified core | None |
| `clients/CA29B/Program` | Executable support | `Char`, `String` for requests |
| `ca29b/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA29B/*` | Refused | None |

## Decisions, and what was rejected

**One type of handle with the client as an index,** and not a second type for the improved client. The two would also be told apart, but every theorem would be stated twice, and comparing the two clients would need a third place.

**The statements are about `CA19F.Client` and `CA19F.Improved`,** and use `ClientRight` and `ImprovedRight`. So a change of what is installed breaks the proof here, and not only a comparison.

**The demands, the replies and what is kept are CA26P's and CA25C's.** The improved client differs in the keys only.

**The private lemmas of `CA26P.Right` about CA25C's value are repeated,** since earlier studies aren't changed.

## Left open

Whether `CA19F` should offer a handle, for which client, and under what name.
