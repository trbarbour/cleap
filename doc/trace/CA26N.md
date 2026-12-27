# Step CA26N: stop before a record gets too large (26 December)

Source: `doc/TASK-AGDA-CA26.md`, CA26N and its acceptance (PR 975). Report `doc/reports/REPORT-CA26N.md`. Starting commit `aa683e36`. New files only, under `agda/clients/CA26N/`, `agda/test/refused/CA26N/` and `agda/ca26n/`, and the step's own lines in `agda/caf3/inventory/CA26N.tsv`. The modules import `Kics` and landed steps only. The script uses the runner of CA10F, the memory reader of CA13B and the lists of ways of CA24N.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private construction allowance, in record entries | `Building.build`, `Limited.InScope` | `build-right`, `entries-bounded` |
| On reaching the bound, no tentative pair is exposed | `Built.full` holds nothing | `build-right`; `pairs-lost`; `ShortRecord`; the third wrong program in `run.py` |
| Ordered outputs, decisions, fuel and status, also for the limit 0 | `limited-search`, `limited-traced`, `flow-search` | `agda/caf2/run.sh roots`; `no-room`; 36,871 requests, 28 with results written by hand |
| Abandoned work is charged | `counting`, `costs` | `in-scope-bounded`; `AbandonedIsFree`; `recorded/count.txt` |
| First and complete demand | the engines `g`, `n`, `B` and the demand `1` | `recorded/measured.txt` |
| No reuse, extensive reuse, and one record larger than the allowance | `triangle`; `loose`, `captured`; the allowances 860, 20 and 31 in `PLAN` | the same |
| An entry count is not a byte bound | report, sections 1 and 6 | `no-entries`; `recorded/memory.txt` |
| A passing neighbour for each negative control | `accepted` in each refused file | four refused files |
