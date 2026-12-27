# Step CA28B: the first solver budget that loses a status (27 December)

Source: `doc/TASK-AGDA-CA28.md`, CA28B (PR 1033). Starting commit `bb8bc9c925daff117bb503269861570213faa7c0`, which has CA27A, CA27C and CA27O. Report `doc/reports/REPORT-CA28B.md`. New files only, under `agda/clients/CA28B/`, `agda/test/refused/CA28B/` and `agda/ca28b/`, with their lines in `agda/caf3/inventory/CA28B.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The first budget at which a fixed query and fuel lose a known quick status, over CA19F and CA25A | `Use.first-loss`; `Right.client-loss`, `shorter-loss`, `safe-loss` | Agda; `run.py` |
| A computable upper limit from the finite hint lists | `Limit.longest-announced`, `quick-limit`, `quick-is-enough` | Agda; `run.py` |
| Stability above it | `Limit.same-report`; `Right.stays` | Agda; `run.py`, two budgets above the limit |
| A bounded linear scan as reference | `Search.scan`, `scan-right` | Agda; `run.py` |
| A faster search justifies its predicate on landed code | `Search.halve`, `halve-right`; `Right.falls`, from `CA27C.Ahead.smaller-dominates` | Agda |
| No loss, a boundary loss, a switch of key order | `Controls.no-loss`, `boundary`, `switched`, `not-switched` | Agda |
| A smallest negative control and a passing neighbour | Three refused files, each with `accepted` | Agda |
| An independent model, inner work, seven interleaved rounds | CA18B's account and separate limits; GHC's counts against a prediction | `run.py`, `recorded.txt`, `measured.txt`, `raw.csv` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA28B/{Limit,Search,Use,Right,Controls}` | Verified core | None |
| `clients/CA28B/Program` | Executable support | `Char`, `String` for requests |
| `ca28b/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA28B/*` | Refused | None |

## Decisions, and what was rejected

**The limit is about one announcement and not about the sum of all.** The number of all constraints is a limit too, but it is larger and its proof isn't simpler: a check that isn't cut off leaves nothing to the next one.

**Two limits.** The longest announcement is the lower one, and it goes through the ordinary search. The other reads the heights only. Both are kept, because their costs were unknown before they were measured.

**The search is over any `knows`, with two premises.** So the proof of the halving doesn't mention the solver, and the premises are the two theorems about it.

**The private lemmas of `CA25A.Right` about a list with one key more in front are repeated** in `Right`, since that module doesn't export them and earlier studies aren't changed.

## Left open

- A search that doubles from below, for statuses that are lost early.
- How the first loss depends on the fuel.
