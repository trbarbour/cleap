# Step CA27O: the repaired key list against the installed client (27 December)

Source: `doc/TASK-AGDA-CA27.md`, CA27O (PR 1016). Starting commit `21913562038502df851c7ddf21934cee070b20b7`, which has CA26O (PR 1072) and #958. Report `doc/reports/REPORT-CA27O.md`. New files only, under `agda/clients/CA27O/`, `agda/test/refused/CA27O/` and `agda/ca27o/`, with their lines in `agda/caf3/inventory/CA27O.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Both repaired modes against `CA19F.Client` and `ClientRight` directly | `Right`, with the installed module in every statement | Agda; `run.py` |
| #958 rechecked | Report, section 2; `CA19F.Client`, `ClientRight` on the base | Agda |
| Exact agreement after erasing reasons in one mode | `Right.exact-mode`, `settled-same` | Agda; `run.py` |
| Information refinement in the other | `Right.improved-mode`, `reply-right`, `never-against` | Agda; `run.py` |
| x, y, x | `Queries.around`; `Controls.around-…` | Agda; `run.py` |
| An empty sum | `Queries.nothing-due`; `Controls.due`, `not-due`, `no-keys` | Agda; `run.py` |
| Disjoint branches | `Queries.forked`; `Controls.branches`; refused `BranchesKnown` | Agda; `run.py` |
| Both indexes compared | `CA22O`'s `Indexes` in every theorem; four choices in `run.py` | `recorded.txt`, `measured.txt` |
| First-key recovery compared | `Use.Recovery`, `Right.same-list` | Agda; `measured.txt` |
| Retained space | The largest live memory of each request | `raw.csv` |
| Repeated requests | Three equal requests in one run | `recorded.txt`, `raw.csv` |
| CA26P's handle left separate | No report is kept between requests | |
| A smallest negative control and a passing neighbour | Refused `ImprovedIsExact`, `BranchesKnown`, each with `accepted` | Agda |
| An independent model, inner work, seven interleaved rounds | CA18B's account and an ordinary search; GHC's counts | `run.py` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA27O/{Queries,Use,Right,Controls}` | Verified core | None |
| `clients/CA27O/Program` | Executable support | `Char`, `String` for requests |
| `ca27o/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA27O/*` | Refused | None |

## Decisions, and what was rejected

**The statements are about the installed module.** Quoting CA26O's would leave a reader to join them with `ClientRight`.

**The way to the first key is an argument**, and the theorems hold for each. Three clients with a proof each were rejected.

**Repeated requests are separate lines of the input.** Several calls in one expression could be shared by GHC, and the count would then say nothing about a user's requests.

**No name is added to `CA19F`.** What users are offered is decided by Tim.

## Left open

That the repaired search visits exactly as many nodes as the installed one. An evidence that knows about keys on different branches.
