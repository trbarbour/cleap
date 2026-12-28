# Step CA32A: the guide's connector problem for all numbers and every fuel (28 December)

Source: `doc/TASK-AGDA-CA32.md`, CA32A and its acceptance (PR 1315). Report `doc/reports/REPORT-CA32A.md`. Starting commit `be9e3a71`. New files only, under `agda/clients/CA32A/`, `agda/test/refused/CA32A/` and `agda/ca32a/`, and the step's own lines in `agda/caf3/inventory/CA32A.tsv`. The modules import `Kics` and landed steps only. No program is compiled.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The connector result for all natural bounds | `Exact.finished` | its type; `computed` |
| Against independent nested enumeration of x + 4y = t | `Loops.filled` with a product | `joined-times`; `returned≅` in inequalities alone |
| Using CA31A | `joined-same`, `joined-after-same` | imported |
| Using CA11H.Exact | its plan and `downwards`; its theorems are for x + 2y | report, section 3 |
| Order | equality of lists | `every-fuel`, `finished` |
| Multiplicity | the same, and one position for each proof | `at-most-once` |
| A sufficient fuel bound | b + c | `finished`; `OneQuestionShort` |
| Exactly what remains true when cut | the loops limited by `questions` | `every-fuel`, `fills`, `too-late`, `needs-all` |
| The certified caller | `ask-joined`, any budget k | `every-fuel` |
| Its loop model | `CA31A.Controls.loops 4` | `certified-loops` |
| Zero bounds | closed cases | `no-pieces`, `long-only`, `short-only` |
| The last affordable draw | closed cases | `last-one`, `one-short`, `both-lost`, `all-pieces` |
| The guide's changed prediction | `without-connector` | `changed`; `WrongPrediction` |
| Initial decisions | none about the two draws | `every-fuel-after`; `AboutTheDraws` |
| A passing neighbour for each negative control | `accepted` in each refused file | three refused files |
