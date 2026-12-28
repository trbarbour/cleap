# Step CA30H: routes for a batch of selected rows (27 December)

Source: `doc/TASK-AGDA-CA30.md` (PR 1202), CA30H. Report `doc/reports/REPORT-CA30H.md`. Base `087b1f369ed54d39dcb70968ec6951830119a4de`, which has CA27P and CA29G. New files only, under `agda/clients/CA30H/`, `agda/test/refused/CA30H/` and `agda/ca30h/`, and the step's own `agda/caf3/inventory/CA30H.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Group requested rows by shared prefixes | `Batch.picks`, `Batch.fates` | `rows-each`, `fates-each`; the counts of `run.py` |
| Restore the caller's order, with duplicate ranks and misses | `Batch.Answers`, `woven`, `divided` | the type; `divided-each`; `in-any-order`; `run.py` |
| Equal to mapping the landed selector, with the same fuel and decisions | `routed-all` | `batch-exact`, `batch-successes`, `batch-CA25F` |
| A cut where presetting the row would change the outcome | `preset` | `cut-for-one`, `preset-fails`, `preset-neighbour`, `Preset` |
| Count row lookup and replay separately, for clustered and scattered ranks | | `run.py`, `recorded.txt`; section 5 of the report |

## Audit of the roots

`CA30H.Batch`, `CA30H.Exact` and `CA30H.Controls`, each at `clients/CA30H/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA30H.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca30h/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA30H/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**No sorting.** Sorting the numbers and undoing it needs a permutation and its proof. Dividing the list keeps the order inside each side, and the list of sides is all that is needed to put the answers back.

**One answer for each question, by the type.** With plain lists, `woven` would need a case for a side that is too short, and a proof that it never occurs.

**Rows first, then routes.** Following the tree while the rows are being found would share nothing more: the rows are found in the order of the request, and the tree draws in its own.

**`if-asked` says that an unasked side isn't made.** Compiled code would leave it out anyway, because it makes values on demand. Here the definition says it.

**The account and the plans of the timings are CA29G's,** so the two reports can be compared.

## Left open

An index of a row's bits, which would make each look at a key cheaper. Choosing between a batch and single selections, which is CA30T.
