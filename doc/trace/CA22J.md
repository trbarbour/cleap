# Step CA22J: a priced product inside a longer search (26 December)

Source: `doc/TASK-AGDA-CA22.md`, CA22J, and its acceptance. Report `doc/reports/REPORT-CA22J.md`. Starting commit `cf83846`, as the brief names it. New files only, under `agda/clients/CA22J/`, `agda/test/refused/CA22J/` and `agda/ca22j/`, and the step's own lines in `agda/caf3/inventory/CA22J.tsv`. The modules import `Kics`, `Link`, `Meaning`, `Search` and landed steps only. The script uses the runner of CA10F and the memory reader of CA13B.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Start from `CA20L.traces-right` and CA13I's traces | the proof of `Continue.continued-right`, by `replayed` and `traces-right` | `agda/caf2/run.sh roots` |
| A third search that can depend on both results and read their keys again | `Continue.Client`, `searching`; the generated `Sums.sums` | `sums-right`; `repeated-keys` |
| Equality to the ordinary bound tree's ordered outcome, for any fuel and decisions | `continued-right`, `nested-right` | the same, and `split-sums` for the generated tree |
| Which decisions and fuel must be threaded | `Threaded.narrowed-runs`; `decision-needed`, `fuel-needed` | `dropped`; `DroppedKey` |
| A continuation with failure, a repeated key, unequal budgets, a cut from a failed path | `Controls`, section 1 | `failing`, `repeated-keys`, `unequal-left`, `cut-by-failures`; `FailedWay`, `ZeroSum` |
| Detect the original budget at every continuation | `threading whole-limit` | `original-budget`; `OriginalBudget`; `run.py fault` |
| Measure full and early demand on a small generated example | `Flow.flowing` for early demand; `agda/ca22j/run.py` | `flowing-right`, `same-stream`; `recorded/` |
| Actual output against an independent oracle | `account` in `run.py` | 7,707 requests, 21 with results written by hand |
| Generated calls inspected and inner work counted | `run.py count` | `recorded/count.txt` |
| A passing neighbour for each wrong variant | `right-way`; `accepted` in each refused file | seven refused files |
