# Step CA29R: the first lost budget, from below (27 December)

Source: `doc/TASK-AGDA-CA29.md`, CA29R (PR 1148). Starting commit `49c4b2cda1e87a60350721feee195a0e01d9600d`, which has CA28B (PR 1145). Report `doc/reports/REPORT-CA29R.md`. New files only, under `agda/clients/CA29R/`, `agda/test/refused/CA29R/` and `agda/ca29r/`, with their lines in `agda/caf3/inventory/CA29R.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Exponential bracketing from budget one, capped at the proved limit | `Search.climb`, `double` | Agda |
| Halving within the last bracket | `Search.between`, which runs CA28B's `halve` | Agda |
| The same first loss or absence as the linear scan | `Search.same-as-scan`; `Right.same-first-loss`, `client-doubled` | Agda; `run.py` |
| Distinct probes counted | `Search.tried`, `tried-distinct`, `between-count`; GHC's count of `CA20F.Use.report-with` | Agda; `recorded.txt` |
| Endpoints cached | `Search.within`; `strictly-between` | Agda; the same count |
| Early, late and absent losses in visits, allocations and time for each key policy | Seven queries, three lists, five ways | `recorded.txt`, `measured.txt`, `raw.csv` |
| A zero bound | `Controls.zero-limit`, `zero-bound` | Agda; `run.py` |
| A smallest negative control and a passing neighbour | Three refused files, each with `accepted` | Agda |
| An independent model, seven interleaved rounds | CA28B's account of every budget, and `tried` in Python | `run.py` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA29R/{Search,Use,Right,Controls}` | Verified core | None |
| `clients/CA29R/Program` | Executable support | `Char`, `String` for requests |
| `ca29r/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA29R/*` | Refused | None |

## Decisions, and what was rejected

**The bracket is searched by CA28B's `halve` on a shifted function,** and not by a new halving. Its theorem is used as it is, and the cached end is a property of the function.

**The climb needs no proof that it ends in time.** When its fuel is used up it goes to the limit, which is right from every budget that knows. That enough fuel is given matters only for `tried-small`.

**The list of tried budgets is a second function beside the search.** A search that returns both would make the statements about the answer longer. GHC's counts connect the two.

**The evidence is that of all draws in all measurements,** so that only the solver's keys differ.

## Left open

Which way to use when nothing is known about the query. This needs a sample of real queries.
