# Step CA31N: summaries of named second trees, kept from call to call (28 December)

Source: `doc/TASK-AGDA-CA31.md`, CA31N and its acceptance (PR 1259). Report `doc/reports/REPORT-CA31N.md`. Starting commit `c0e7d49f`. New files only, under `agda/clients/CA31N/`, `agda/test/refused/CA31N/` and `agda/ca31n/`, and the step's own lines in `agda/caf3/inventory/CA31N.tsv`. The modules import `Kics` and landed steps only. The script uses the accounts and runners of CA29M and CA30N.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA30N on a sequence of products sharing a named second tree | `Calls.session` | `session-fine`; `reused`, `reused-later` |
| Bound the number of summaries | `Limits.most`, `trim` | `trim-within`, `session-fine`; `driven-out`, `OneTooMany` |
| Bound their total keys | `Limits.room`, `trim` | the same; `both-kept`, `too-large` |
| Separately from each call's limits | `Reply.prepared` beside the stream | `Fine.own-limits`, `Fine.key-work`; `its-own-work`, `too-dear` |
| Lookup agrees with reconstruction: name interpretation | `tree-of` is a parameter of the shelf | `kept-or-found`; `ChangedMeaning` |
| The same fuel and decisions | `Label`, `same-label` | `kept-or-found`; `OtherDecisions` |
| A changed decision under the same name | `same-decisions` | `another-decision`, `opposite`; the first wrong program |
| Eviction | `trim`, `put` | `driven-out`; 2 of the wrong programs |
| Zero capacity | `trim` | `no-capacity` |
| First-pair latency, and whether keys dominate it | `Prepare` | `recorded/measured.txt`, `recorded/counted.txt` |
| Order, multiplicity and status | the equations of CA30N | `Fine.same-results`, `any-shelf` |
| A passing neighbour for each negative control | `accepted` in each refused file | three refused files |
| An independent model, seven interleaved rounds, raw samples | `agda/ca31n/run.py` | 1,500 sequences and 13 requests written by hand; `recorded/samples.csv` |
