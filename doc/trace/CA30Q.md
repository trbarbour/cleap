# Step CA30Q: the certified client, the asking client and the indexed witness in one mixed caller (27 December)

Source: `doc/TASK-AGDA-CA30.md`, CA30Q and its acceptance (PR 1202). Report `doc/reports/REPORT-CA30Q.md`. Starting commit `43291a8f`, which has CA30A (PR 1214) and CA30C (PR 1224). New files only, under `agda/clients/CA30Q/`, `agda/test/refused/CA30Q/` and `agda/ca30q/`, and the step's own lines in `agda/caf3/inventory/CA30Q.tsv`. The modules import `Kics` and landed steps only. The script uses the accounts and runners of CA13B, CA29Q and CA30C.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The installed certified API | policy `certified`: `ask-chain-after` from `CA19F.Certified`, else `CA19F.Client` | `evidence-exact`, `installed-exact` |
| CA29Q | policy `asking`: `CA29Q.Proposal.ask-after` | `answer-exact` |
| The indexed witness | policy `indexed`: `CA30C.Use.ask-path`, then `settle` | `path-list`, `path-right`, `settle-right` |
| A real mixed caller | `Desk.page` with seven kinds of question, each with its own decisions, budget, fuel and path | `page-exact`, `total-exact`; `mixed-page`, `complete-page`; 300 random pages |
| Exact settlement against ordinary search | `answer`, `reply` | `answer-exact`, `reply-exact`, without a premise; 156,306 requests |
| Record refusals | way `w` of the program; the malformed and refused inputs | `computed-known`, `crossed-kept`; `recorded/check.txt` |
| Record unresolved statuses | `first-reply` | report, section 3; `recorded/check.txt` |
| Proof burden | `Posed.evidence`, `pose` | report, section 4; `NoEvidence` |
| Fallback costs | first and settled reply of each policy | report, section 5; `recorded/measured.txt`, `recorded/raw.csv`, counts in `recorded/check.txt` |
| Preserve an exhausted refusal | `settle` looks at the second search | `stays-exhausted`; `ended-kept`, `crossed-kept`, `hasty-is-wrong`; `RefusedIsCut`; the first wrong desk |
| An adoption recommendation only | report, section 7 | no installed file is changed |
| Initial decisions, fuel, order, multiplicity and status | the equations are about whole outcomes | `after-it`; 103,076 requests after decisions |
| A passing neighbour for each negative control | `accepted` in each refused file | three refused files |
| An independent model, seven interleaved rounds, raw samples | `agda/ca30q/run.py` | `recorded/` |
