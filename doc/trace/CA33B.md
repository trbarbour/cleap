# Step CA33B: the guide's search after any first decisions (29 December)

Source: `doc/TASK-AGDA-CA33.md`, CA33B and its acceptance (PR 1378). Report `doc/reports/REPORT-CA33B.md`. Starting commit `5a3df3da`. New files only, under `agda/clients/CA33B/`, `agda/test/refused/CA33B/` and `agda/ca33b/`, and the step's own lines in `agda/caf3/inventory/CA33B.tsv`. The modules import `Kics`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Initial decisions about the draws | `Search.searched`, for any list | its type has no premise about δ |
| Permitted values on each reachable path | `rest`, `paths` | `rest-falls`, `rest-below`; `out-of-order` |
| Remaining questions on it | the second numbers of `paths` | `out-of-order` |
| Ordered outcomes | `after-any`, `certified-any` | their types; `Controls`; `RemovedPair` |
| Exhaustion by the most open questions | `finished`, `needed` | their types; `OneShort` |
| The open case recovered | `open-rests`, `open-again` | their types |
| A preset that removes a valid pair | `not-four` | `RemovedPair` |
| A key made unreachable | `unreachable` | by `refl` |
| Conflicting repeated decisions | `conflict`, `repeated` | `LastCounts` |
| A partial draw with no fuel | `no-fuel` | by `refl` |
| CA32B's charge at run time | `charged-any` | its type; `at-run-time` |
