# Step CA30C: a path tested with one walk (27 December)

Source: `doc/TASK-AGDA-CA30.md`, CA30C (PR 1202). Starting commit `087b1f369ed54d39dcb70968ec6951830119a4de`, which has CA29S (PR 1196). Report `doc/reports/REPORT-CA30C.md`. New files only, under `agda/clients/CA30C/`, `agda/test/refused/CA30C/` and `agda/ca30c/`, with their lines in `agda/caf3/inventory/CA30C.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| One path collection under consistent decisions | `Once.walk`; `Path.follow`, `same-path` | Agda; GHC's counts of `along` |
| Indexed support inclusion | `Once.mark`, `has`, `met?` | Agda; counts of `mark`, `find` |
| The same witness decision as the original test for the chosen path | `Once.once?`, `Use.same-answer`, `same-answer-path`, `same-ask` | Agda; `run.py` |
| Path visits counted separately from dictionary work | The two first numbers of each cell | `recorded.txt` |
| Long `weighed`, a missing last key, opposite occurrences | `Controls` 1 and 2; `CASES` in `run.py` | Agda; `recorded.txt`, `measured.txt` |
| The cost of building the index | Counts of `mark` and `insert`; it is in every time | `recorded.txt`, `raw.csv` |
| A smallest negative control and a passing neighbour | Two refused files, each with `neighbour` | Agda |
| An independent model, seven interleaved rounds | The path followed once more in Python | `run.py`, `raw.csv` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA30C/{Once,Path,Use,Controls}` | Verified core | None |
| `clients/CA30C/Program` | Executable support | `Char`, `String` for requests |
| `ca30c/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA30C/*` | Refused | None |

## Decisions, and what was rejected

**The index is CA19G's, with an own way to write.** `insert` would keep a key once for each time that it is met.

**The path stays a function of the key.** A walk with its own list of bits would need a proof that they are consistent. An index of decisions is one such function.

**The client gives its own list of keys to the test,** through `CA23Q.Use.quick-with-one`. The test alone takes the keys with their repetitions, since to leave them out costs as many steps.

## Left open

A proved bound on the work. The test with decisions that aren't taken into the query.
