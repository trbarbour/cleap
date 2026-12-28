# Step CA31B: settling from the first report (28 December)

Source: `doc/TASK-AGDA-CA31.md`, CA31B (PR 1259). Starting commit `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7`, which has CA30C (PR 1224) and CA30Q (PR 1248). Report `doc/reports/REPORT-CA31B.md`. New files only, under `agda/clients/CA31B/`, `agda/test/refused/CA31B/` and `agda/ca31b/`, with their lines in `agda/caf3/inventory/CA31B.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A settlement path for CA30Q's indexed policy that reuses the pruned report on a refused witness | `Settle.whole-on`, `by-path`; `Desk.settling-reply` | Agda; `run.py` |
| Exact ordered outcomes for all budgets, fuel and prior decisions | `Right.whole-right`, `path-settled`; `Desk.page-same` | Agda; `run.py` |
| The supported domain | Every offer, without a package too; no premise | The types |
| A refused case that exhausts and one that cuts | `Controls.refused-ends`, `refused-cut` | Agda; `recorded.txt` |
| Repeated visits instrumented | `Visits.visited-once`, `never-more`; `Controls` 3; counts of `walk` and `search` | Agda; `recorded.txt` |
| Compared with restarting, CA29Q and ordinary search on bundle and computed draws | `CASES` in `run.py` | `recorded.txt`, `measured.txt` |
| No second evaluation of the first solver in a helper | One call of `made-on`; `walk` is entered as often as for the first reply alone | `recorded.txt` |
| A smallest negative control and a passing neighbour | Two refused files, each with `neighbour` | Agda |
| An independent model, seven interleaved rounds | CA30Q's account of the searches | `run.py`, `raw.csv` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA31B/{Settle,Right,Visits,Desk,Controls}` | Verified core | None |
| `clients/CA31B/Program` | Executable support | `Char`, `String` for requests |
| `ca31b/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA31B/*` | Refused | None |

## Decisions, and what was rejected

**The decisions are taken into the query as in CA30C,** also when there are none. CA29Q's client copies nothing then. This way the settlement is the only difference to CA30Q's indexed policy.

**The proof puts landed theorems together.** `Right.in-parts` says that the outcome is what CA30C tells, or else what CA23Q settles, both from the same report. No new proof about the search was needed.

**The path is tried before the second search.** The other order would never need the path.

## Left open

One report for the first reply and the settled one. When to leave out the test of the path.
