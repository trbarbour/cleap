# Step CA32N: a limit for the nodes of kept summaries (28 December)

Source: `doc/TASK-AGDA-CA32.md`, CA32N and its acceptance (PR 1315). Report `doc/reports/REPORT-CA32N.md`. Starting commit `be9e3a71`. New files only, under `agda/clients/CA32N/`, `agda/test/refused/CA32N/` and `agda/ca32n/`, and the step's own lines in `agda/caf3/inventory/CA32N.tsv`. The modules import `Kics` and landed steps only. The script uses the accounts and runners of CA29M, CA30N and CA31N.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Bound by reachable nodes as well as keys and slots | `Limits`, `trim` | `trim-within`; `driven-out`, `TooManyNodes`, `none-kept` |
| Charge conservatively when sharing is unknown | each summary in full; a promise at its work | `memory-bounded`, `covered`; `both-charged` |
| Admission preserves all limits | `put` | `put-within`, `too-large` |
| Replacement | `take-out`, `served`, `settle` | `in-front`, `settle-within`; `replaced`, `promise` |
| Eviction | `trim` | `trim-within`; `driven-out` |
| Ordinary replies | the type of the keys | `Fine.same-results`, `any-shelf`; `same-replies`, `without-room` |
| Measuring can't force a traversal | the size is read off the price | `size-right`, `SmallerSize` |
| None before a first pair without being declared | promises, `settling` | `Fine.key-work`, `by-numbers`; `unseen`; `recorded/counted.txt` |
| `woven 6` | measured and counted | `recorded/` |
| An oversized rejected summary | `trim` | `rejected`, `too-large`; one node short in `counted.txt` and `samples.csv` |
| A repeat hit | `served` | `repeat-hit`, `put-found` |
| Bytes and traversal costs separately | report, sections 1 and 5 | `recorded/memory.txt`, `recorded/counted.txt` |
| A passing neighbour for each negative control | `accepted` in each refused file | three refused files |
| An independent model, seven interleaved rounds, raw samples | `agda/ca32n/run.py` | 1,500 sequences and 12 inputs written by hand; `recorded/samples.csv` |
