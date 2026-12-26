# Step CA22K: a shared right search when the common keys are decided (26 December)

Source: `doc/TASK-AGDA-CA22.md`, CA22K, and its acceptance. Report `doc/reports/REPORT-CA22K.md`. Starting commit `cf83846`, as the brief names it. New files only, under `agda/clients/CA22K/`, `agda/test/refused/CA22K/` and `agda/ca22k/`, and the step's own lines in `agda/caf3/inventory/CA22K.tsv`. The modules import `Kics`, `Link` and landed steps only. The script uses the runner of CA10F and the memory reader of CA13B.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Generalise CA20L's product to overlap that the incoming store has decided | `Condition.settled-harmless`, with `harmless-right` and `reachable-right` | `agda/caf2/run.sh roots`; `preset-pairs` |
| The sufficient agreement condition for every left success | `Condition.Harmless`, `harmless-right` | the same |
| A conservative test with an ordinary fallback | `Tests.checked`, `Tests.guarded` | `checked-right`, `guarded-right`: no premise on the trees |
| Order, multiplicity, failure price, trace decisions | equalities with `search` and `traced` | `guarded-search`, `guarded-traced`, `checked-search`, `checked-traced` |
| One preset shared key | `Controls`, section 1 | `preset-tests`, `preset-pairs`, `preset-cut`, `preset-traces` |
| The same key open | section 2 | `open-right`, `open-wrong`, `decided-first`; `OpenKey` |
| A conflicting branch that never succeeds | section 3 | `conflict-tests`, `harmless`, `not-settled`, `failure-price`; `FailureForgotten` |
| An unrelated decision of the caller | section 4 | `unrelated-right`; `UnrelatedDecision` |
| Count the inspection overhead | `Overhead`; `run.py count` | `before-most`, `at-success-most`, `comparisons`; `recorded/count.txt`; `FreeInspection` |
| No claim for a value-dependent bind | `FixedTree` refuted | `value-matters` |
| Actual output against an independent oracle | `account` in `run.py` | 9,188 requests, 20 with results written by hand; `recorded/fault.txt` |
| A passing neighbour for each wrong variant | `accepted` in each refused file | six refused files |
