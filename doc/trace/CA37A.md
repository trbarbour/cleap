# Step CA37A: cheaper selection of names and guard (31 December)

Source: `doc/TASK-AGDA-CA37.md`, CA37A and its acceptance (PR 1637). Report `doc/reports/REPORT-CA37A.md`. Starting commit `d9903a84`. New files only, under `agda/clients/CA37A/`, `agda/test/refused/CA37A/` and `agda/ca37a/`, and the step's own lines in `agda/caf3/inventory/CA37A.tsv`. The modules import `Kics`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A finite representation of admissible pairs | `table`, `decide` | `decide-is`; `rows` |
| Computation shared across candidate deletions | `mark`, `candidate` | `candidate-is`; `outside`; `MarkedAnyway` |
| Names first, the old tie break | `quick` | `quick-is`; `names-first`, `order`; `LaterFirst` |
| Duplicates | `candidate` with an unwanted pair | `copies` |
| The exact selected route | `route-of` | `quick-is`; `run.py check` |
| Refusal evidence | `refusal-of` | its type; `refused`; `NoEvidence` |
| Actual CA36Q replies at low fuel | `ask` | `same-reply`; `replies`; `run.py check` |
| Selection alone at 10 to 40, allocation, residency, a batch, sparse exclusions, contradictions | `ca37a/run.py` | `ca37a/raw.csv`, `ca37a/times.txt` |
| A safe stop | `run.py`: 4 GB and 120 s for a run | no run was stopped |
