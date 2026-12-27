# Step CA26C: the work of a quick verdict and settling (26 December)

Source: `doc/TASK-AGDA-CA26.md`, CA26C (PR 975). Starting commit `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b`. Report `doc/reports/REPORT-CA26C.md`. New files only, under `agda/clients/CA26C/`, `agda/test/refused/CA26C/` and `agda/ca26c/`, with their lines in `agda/caf3/inventory/CA26C.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Traversals of CA24M and CA23Q as lists of tree addresses | `Visits.trace`, `settling`; `Right.firsts`, `seconds` | `Partition.trace-right`; Agda |
| When visited and revisited subtrees partition the ordinary visits | `Partition.partition`; `Right.splits` | Agda |
| Separately: a cut | `Controls.cut-at-once`; `Visits.second` | Agda, by `refl` |
| A decisive price test | `Right.known-needs-none`; `Controls.decided-by-evidence` | Agda |
| Settling that stops early | `Partition.settling-some`; `Controls.stops-early` | Agda |
| A witness against unconditional equality | `Controls`, sections 2 and 3 | Agda; refused `AlwaysAll` |
| Generated entries on small trees | `run.py`, section 2 | GHC's counts, `recorded.txt` |
| No new handle, CA19F unmodified | New files only | The gate |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA26C/{Lists,Visits,Partition,Right,Controls}` | Verified core | None |
| `clients/CA26C/Program` | Executable support | `Char`, `String` for requests |
| `ca26c/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA26C/*` | Refused | None |

## Decisions, and what was rejected

**Lists of addresses, and not counts.** Equal counts wouldn't say that no node is visited twice. The counts follow from the lists.

**The trace is a second definition beside the landed search**, with a proof that its report is the same. Adding addresses to the landed search would have changed a shared module.

**The theorem about the partition assumes nothing of the hints.** A false hint makes the result wrong and not the account of the work.

## Left open

The solver's own work. An exact count for a settled `cut`. The bound for a client that keeps its report between requests.
