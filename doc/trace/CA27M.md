# Step CA27M: one limit for all records that are alive together (27 December)

Source: `doc/TASK-AGDA-CA27.md`, CA27M and its acceptance (PR 1016). Report `doc/reports/REPORT-CA27M.md`. Starting commit `d4b040b4`. New files only, under `agda/clients/CA27M/`, `agda/test/refused/CA27M/` and `agda/ca27m/`, and the step's own lines in `agda/caf3/inventory/CA27M.tsv`. The modules import `Kics` and landed steps only. The script uses the runner of CA10F, the memory reader of CA13B and the lists of ways of CA24N.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| One allowance through construction, suspended parents, consumption and release | `Live.Run`: the free places go through `scope`, `within` and `at-answer` | `live-kept`; the first two wrong programs in `run.py` |
| Conservation | `Account.Kept`, over the stream of notes | `live-kept`, `live-bounded`; `NeverReleased` |
| Exact ordered observations on fallback, also with allowance 0 and after a parent has emitted | `live-means`, `live-traced` | `not-together`, `none-at-all`, `same-pairs`; 75,433 requests, 29 with results written by hand |
| Two records that fit one by one and exceed the joint limit | `Controls.in-each-other`, `Shapes.nested` | `both-fit`, `not-together`; `BothAlive` |
| Failed construction is charged | `given-up` carries the places it filled; `highest`, `all-made` | `charged`; `GivenUpIsFree` |
| Live entries against measured residency | the demand `h`, `run.py memory` | `recorded/memory.txt` |
| Continuations and bytes as explicit exclusions | report, sections 1 and 6 | |
| A passing neighbour for each negative control | `accepted` in each refused file | four refused files |
