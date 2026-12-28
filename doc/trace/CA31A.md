# Step CA31A: the guide's connector problem through CA19F.Certified (28 December)

Source: `doc/TASK-AGDA-CA31.md`, CA31A and its acceptance (PR 1259). Report `doc/reports/REPORT-CA31A.md`. Starting commit `c0e7d49f`. New files only, under `agda/clients/CA31A/`, `agda/test/refused/CA31A/` and `agda/ca31a/`, and the step's own lines in `agda/caf3/inventory/CA31A.tsv`. The modules import `Kics` and landed steps only. The script uses the runners of CA13B and CA30C.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The guide's example in an own namespace, from the published equations | `Stock.fit`, `Stock.joined`, `Stock.ask` | `plain`, `costed`, `impossible`, `undecided` |
| A real packaged offer | `fit-offer`, `joined-offer`, `heavy-offer` | `all-packaged` |
| The evidence that a user supplies | `drawn`, `joined-chain` | `SwappedDraws`; report, section 2 |
| The call after a preset | `joined-after`, `joined-given` | `joined-after-same`; `three-short`, `no-short`, `no-short-cut`; 129,600 requests |
| Correspondence with the guide problem, with order and fuel | `Same.guide` | `one-tree`, `fit-same`, `joined-same`, `heavy-same`, without a premise; `OtherSupply` |
| The first missing operation, and the closest faithful restriction | `Charge.charged` | `no-package`, `only-the-search`, `one-and-two`; `ChargeArgument` |
| A fallback doesn't demonstrate pruning | counts of both searches | `recorded/check.txt`; `not-told` |
| Hand enumeration on small bounds | `Controls.loops` | `same-as-loops`; the account of `run.py` |
| A changed connector charge | `heavy` | `changed-charge`; `OldCharge`; the first two wrong programs |
| User-written lines and the first confusing error | report, sections 1, 2 and 5 | `OtherSupply` |
| Initial decisions, fuel, order, multiplicity and status | the equations are about whole outcomes | `no-short-cut`, `nothing-given` |
| A passing neighbour for each negative control | `accepted` in each refused file | four refused files |
| An independent model, seven interleaved rounds, raw samples | `agda/ca31a/run.py` | `recorded/` |
