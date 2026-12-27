# Step CA26M: predict from the source whether records serve twice (26 December)

Source: `doc/TASK-AGDA-CA26.md`, CA26M and its acceptance (PR 975). Report `doc/reports/REPORT-CA26M.md`. Starting commit `aa683e36`. New files only, under `agda/clients/CA26M/`, `agda/test/refused/CA26M/` and `agda/ca26m/`, and the step's own lines in `agda/caf3/inventory/CA26M.tsv`. The modules import `Kics` and landed steps only. The script uses the runners of CA10F and CA13B, and joins ways as CA24N's account does.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A conservative source criterion for an initial shared draw followed by independent left choices | `Order`, `Forecast.forecast` | `foreseen`; `agda/caf2/run.sh roots`; the order of the draws in `run.py check` |
| Built on CA21N, CA22N and CA24N | CA21N's `origin`, CA22N's place in the pair, CA24N's product | `foreseen-records` |
| What it predicts about reuse | `foreseen-records`, `foreseen-reuse` | `recorded/count.txt` |
| The environment | `Flat`, `Outer.Goods` | `with-the-word`, `without-it`, `word-needed`; `NoWord` |
| The fuel to reach two successes | `Twice`, `two-below`, `captured-reuse` | `two-units`, `three-units`; `TwoUnitsAreEnough` |
| Shared keys alone are insufficient | `triangle-no-reuse`; `late` against `early` | `all-share`, `of-early`, `of-late`; `LateIsForeseen`, `TriangleReuses` |
| Captured, triangle, early and late against actual record counts | `run.py count`, on CA24N's `record-of` | `recorded/count.txt`, 42 cases, all equal to the account |
| Classification charged separately | the request `v` | `recorded/measured.txt` |
| The continuation and runtime dispatch left alone | no such module here | the list of files |
| Actual output against an independent model | `account` in `run.py` | 3,066 requests, 26 with results written by hand |
| A passing neighbour for each negative control | `accepted` in each refused file | four refused files |
