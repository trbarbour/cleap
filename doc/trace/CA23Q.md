# Step CA23Q: one price test in the indexed search (26 December)

Source: `doc/TASK-AGDA-CA23.md`, CA23Q (PR 813). Starting commit `b3d5096a5c1aea4db61688aa3f38826f9064c943`, which has CA22L (PR 767) and CA22O (PR 803). Report `doc/reports/REPORT-CA23Q.md`. New files only, under `agda/clients/CA23Q/`, `agda/test/refused/CA23Q/` and `agda/ca23q/`, with their lines in `agda/caf3/inventory/CA23Q.tsv`. CA15E, CA19F, CA19G, CA20F, CA21L, CA22L, CA22O, the runtime, the generator, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A single price test in the indexed client | `Use.told-late`, `quick-one`, on CA22O's `made-on` with CA22L's `has-fuel` | The runner demands the steps of one test, and none for a subtree's price |
| Equality of the quick verdict, the unknown reason included | `Right.one-quick`, `same-ask` | For every choice of the indexes, evidence, route and offer; refused `OneReason` |
| Equality of the settled outcome | `Right.one-whole`, `same-outcome`, `outcome-one` | The runner compares it too |
| Joint demand distinguished from status alone | `Use.verdict-alone` | `Right.same-alone`; the runner demands no search if all draws have fuel, and one test in any case |
| All four combinations on the same build | Ways `p`, `o`, `i`, `b` of `Program` | `recorded.txt`, `measured.txt`; the savings add up |
| No skips, low fuel, carried and unused draws | `run.py`, `CASES` | The same; `Controls.nothing-skipped`, `refuted-at-once`, `others-say` |
| The estimate of 9 ms | Report, sections 1 and 4 | `measured.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA23Q/{Use,Right,Controls}` | Verified core | None |
| `clients/CA23Q/Program` | Executable support | `Char`, `String` for requests |
| `ca23q/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA23Q/*` | Refused | None |

## Decisions, and what was rejected

**The test is made last.** CA22L's order makes it also where nothing was skipped. With many unused draws all their keys are then gathered for nothing. `Controls.tests-always` keeps that order as a control.

**The verdict alone tests first**, and only with the evidence of all draws. The sum's keys say nothing about the part that was walked (CA22L's `SumAlone`), so there a search is needed anyway. The failed test's result is handed on, and isn't computed again.

**No new report and no new search.** CA22O's `made-on` is used as it is, so that the four combinations differ only in how the status is read and which indexes are used.

**The proofs go through CA22L's functions.** Each function here is shown equal to CA22L's for every choice of the indexes. The theorems about CA20F and the ordinary search follow.

## Left open

Adoption in CA19F or CA20F.
