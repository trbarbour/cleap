# Step CA29N: one question for each decision, and the answer kept for the way back (27 December)

Source: `doc/TASK-AGDA-CA29.md`, CA29N and its acceptance (PR 1148). Report `doc/reports/REPORT-CA29N.md`. Starting commit `b19ded70`. New files only, under `agda/clients/CA29N/`, `agda/test/refused/CA29N/` and `agda/ca29n/`, and the step's own lines in `agda/caf3/inventory/CA29N.tsv`. The modules import `Kics` and landed steps only. The script uses the account and the runner of CA28M.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Cache the answer to the membership question on descent for use on return | `Kept.Answers`, `enter`, `turn`, `leave` | `enter-same`, `turn-same`, `leave-same`; `AnswerKeptTooLong` |
| Agreement with fresh lookup | `ask-all` | `same-run`, `noted-same`, `begun-same`, without a premise |
| Under shadowing | the caller's decisions | `shadowed` |
| Under repeated keys | a key that is decided already is no split | `comes-again` |
| Under nested scopes | `leave`, `turn` | `found-again`; `NotRestored`; trees `woven` |
| A key irrelevant to the second tree | the record stays in scope | `irrelevant`; `IrrelevantIsRelevant`; trees `loose` |
| A decision that must be restored | the outer record above the decision | `restored`; the wrong programs that keep the inner record or lose the outer one |
| Count actual comparisons, in `captured` and `common-last` | GHC's count of `known` | `run.py count`, equal to the account; `recorded/count.txt` |
| Count retained state | one answer for each decision of the way | the column "most answers kept"; `recorded/memory.txt` |
| Cost under zero and abundant work credit | budgets of nothing, half and enough | `recorded/measured.txt`; `no-credit` |
| The entry-limit experiment is separate | no limit on entries here | imports of `Kept` |
| Order, multiplicity, fuel, decisions and status | the equation of whole runs | `kept-states`, `kept-search`; `CutForgotten` |
| A passing neighbour for each negative control | `accepted` in each refused file | four refused files |
| An independent model, seven interleaved rounds, raw samples | `agda/ca29n/run.py` | 36,319 requests, 31 with results written by hand; `recorded/samples.csv` |
