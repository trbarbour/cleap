# Step CA25P: records in scope for a dependent client (26 December)

Source: `doc/TASK-AGDA-CA25.md`, CA25P and its acceptance (PR 927). Report `doc/reports/REPORT-CA25P.md`. Starting commit `89dd143e`, a `main` with CA23R and CA24N. New files only, under `agda/clients/CA25P/`, `agda/test/refused/CA25P/` and `agda/ca25p/`, and the step's own lines in `agda/caf3/inventory/CA25P.tsv`. The modules import `Kics` and landed steps only. The script uses the runner of CA10F, the memory reader of CA13B and the lists of ways of CA24N.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Scoped records for the dependent continuation | `Scoped.with-records`, `Joining.in-scope` | `records-right`; `agda/caf2/run.sh roots` |
| Actual outgoing decisions and fuel | `listed-means`, `scope-states` | `own-states`, `read-again`, `last-unit`; `WayOfAnother`, `FuelOfTheRecord`; the demand `t` and the continuation `r` in `run.py` |
| The full trace equation, with the fallback | `scope-states`, `scope-search`, `in-scope-right` | `agda/caf2/run.sh roots` |
| Shared keys early and late | `common-first`, `common-last` in `PLAN` | `both-places`; `recorded/measured.txt`, `recorded/count.txt` |
| No reuse | `triangle` in `PLAN`; the engine `S` | the same |
| A failing continuation | the continuation `f` | `failing`; `FailureHidesCut` |
| The ordinary first branch as baseline | the engines `s` and `R` | the first answers in `recorded/measured.txt` |
| A record must know the shared decisions | `Successes.Good`, `Notes` of CA24N | `notes-matter`; `KeyForgotten` |
| Actual output against an independent model | `account` and `states` in `run.py` | 61,742 requests, 20 with results written by hand |
| A passing neighbour for each negative control | `accepted` in each refused file | four refused files |
