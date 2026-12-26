# Step CA24P: the combined route behind a private copy of CA19F's interface (26 December)

Source: `doc/TASK-AGDA-CA24.md`, CA24P (PR 866). Starting commit `93edbb2ede7a4b63c2a06798afc65fd7be774b8c`, which has CA23Q (PR 860). Report `doc/reports/REPORT-CA24P.md`. New files only, under `agda/clients/CA24P/`, `agda/test/refused/CA24P/` and `agda/ca24p/`, with their lines in `agda/caf3/inventory/CA24P.tsv`. CA19F, CA20F, CA21L, CA22L, CA22O, CA23Q, the runtime, the generator, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA23Q's route behind a private copy of the CA19F interface | `Package`, with CA19F's own packages, offers, routes and trees | `ask-quick` and `ask` have CA19F's types, with the form as one more argument |
| Observable correspondence | `Right.ask-quick-same`, `ask-same` for the same keys; `answers-same`, `outcome-same`, `told-right`, `no-contradiction` for the shorter list | For every package, supply, environment, budget and fuel; refused `SameTold`, `TestAlone` |
| Reasons where exposed | `ask-explained`, `ask-status` | `Right.explained-same` (CA20F's reason), `status-same`; `Controls.copy-explains` |
| Joint, verdict-only and settled demand against unmodified CA19F | Demands `a`, `j`, `q`, `o`, `g`, `e`, `v` of `Program` | `recorded.txt` for outputs and counts, `measured.txt` for times |
| No skips, and partial evidence | `run.py`, `CASES` | The same; `Controls.nothing-skipped` |
| The cost of settling an unknown result | Demands `o` and `g` | The same |
| A migration diff, with no package change | `ca24p/migration.patch`, and `in-place.patch` for comparison | `run.py migrate`, on copies; `migrated.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA24P/{Package,Right,Controls}` | Verified core | None |
| `clients/CA24P/Program` | Executable support | `Char`, `String` for requests |
| `ca24p/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA24P/*` | Refused | None |

## Decisions, and what was rejected

**The copy has two forms.** With CA19F's keys nothing changes for a user, reasons and all, so the change is a refactoring. With the shorter list a user can be told more. The two are separate decisions.

**The migration adds a module.** The new route is built on CA19F's own module, so CA19F.Package can't import it: that is a cycle. The route written out inside the package breaks the proofs that unfold its functions. Both were tried or read off the imports, and `in-place.patch` is the second.

**The verdict alone tests first with the same keys.** All draws are then the evidence, and with fuel for them no search is needed. A failed test isn't passed on here.

**No new search, test or report.** The copy uses CA22O's `made-on` and CA23Q's functions as they are.

## Left open

Whether CA19F's users move to the copy, and in which form. That is Tim's decision.
