# Step CA22F: when the successful rows are in order (26 December)

Source: `doc/TASK-AGDA-CA22.md`, CA22F. Report `doc/reports/REPORT-CA22F.md`. Base `cf83846ae29528ce7e2e739ab03a8aba67974fe8`. New files only, under `agda/clients/CA22F/`, `agda/test/refused/CA22F/` and `agda/ca22f/`, and the step's own `agda/caf3/inventory/CA22F.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A structural criterion for the successful completions to be lexicographic, after filtering failures and halts | `Span.span`, `join`, `ordered?` | `Exact.exact`, `Exact.literal` |
| Adjacent nonempty subtrees via their extreme successful rows | `edge`, `rising`, `empty` | `block-edges`, `joined` |
| Soundness and completeness against the filtered list | `exact` (both directions), `literal` | Accepted for all trees; the second for all covered ones |
| Without constructing all its assignments | `ordered?` makes first and last rows only | `run.py`: the listing solver is entered 0 times |
| An inverted split hidden by a failing side | `hidden-inversion` | By computation |
| An empty middle branch | `empty-middle` | By computation; `not-side-by-side`, `AcrossTheGap` |
| An earlier unused key | `unused-key` | By computation; `not-first-rows`, `UnusedKeyFirst` |
| A constant returned value | `constant` | By computation |
| Separate ordering full rows from ordering values | `rising-results`, `falling-results` | `not-results-tell`; both kinds counted by `run.py` |
| Report the cost of computing extrema | `run.py`, `counted` and `measured` | `recorded.txt`, `times.txt`, `raw.csv` |

## Audit of the roots

`CA22F.Span`, `CA22F.Exact` and `CA22F.Controls`, each at `clients/CA22F/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA22F.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca22f/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA22F/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**A value for each part of the tree, not a pass over neighbouring ends.** Two ends with an empty branch between them do meet, so "neighbouring" needs care in a list. In the tree, an empty part just leaves the other one as it is.

**CA18D's `Rising` as the meaning of "in order".** It was there before, and it relates each row to all later ones, so the theorem says more than a comparison of neighbours.

**First and last rows from the decisions, not from the list.** With `false` or `true` at each open key no list of open keys is needed, and a comparison makes only the positions that it reads.

## Left open

Where the first inversion is. Whether a tree that is in order with enough fuel was in order at every smaller fuel.
