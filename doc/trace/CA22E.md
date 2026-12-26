# Step CA22E: only the first answers of a shared plan (26 December)

Source: `doc/TASK-AGDA-CA22.md`, CA22E, and its acceptance. Report `doc/reports/REPORT-CA22E.md`. Starting commit `cf83846`, as the brief names it. New files only, under `agda/clients/CA22E/`, `agda/test/refused/CA22E/` and `agda/ca22e/`, and the step's own lines in `agda/caf3/inventory/CA22E.tsv`. The modules import `Kics` and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA20B's walk with a quota on answers, private | `Prefix.paged` | `agda/caf2/run.sh roots` |
| The prefix and an explicit reason for stopping | `Prefix.Page`, `Stop` | `ended-says`, `filled-says` |
| Equal to the first k answers of the runtime | `Prefix.paged-search`, `front-is` | the same |
| Completeness justified by the remaining status | `Prefix.complete`, only for `ended j exhausted` | `CompleteWhenFilled` |
| Repeated values and the solver's order | `front-is` is an equality of lists | `repeated`; `OtherOrder` |
| A materialised block is charged when the page stops early | `Work.charged`, `made` against `read` | `wide-block`; `FreeBlock` |
| Quota zero, a success then a cut, a failing right side, a dear sibling | `Controls` | `zero-quota`, `two-asked`, `all-of-lonely`, `beside-huge` |
| Count solver calls, forced blocks and inspected rows | `Work.Cost`; `run.py` | `charged-is`, `read-is`, `never-more`, `sibling-free`; `recorded/counts.txt` |
| A full page doesn't mean that the search is exhausted | `Controls`, section on filled pages | `filled-not-exhausted`, `filled-not-cut`, `filled-not-all`, `filled-not-more`; `FilledIsAll` |
| Actual output against an independent oracle | `account` in `run.py` | 15,131 requests, 18 with results written by hand; `recorded/counts.txt` |
| A passing neighbour for each wrong variant | `accepted` in each refused file | six refused files |
