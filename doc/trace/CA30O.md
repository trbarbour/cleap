# Step CA30O: two adjacent pages make one (27 December)

Source: `doc/TASK-AGDA-CA30.md`, CA30O (PR 1202), and Tim's request of 27 December, 20:04 UTC. Starting commit `087b1f369ed54d39dcb70968ec6951830119a4de`. Report `doc/reports/REPORT-CA30O.md`. New files only, under `agda/clients/CA30O/`, `agda/test/refused/CA30O/` and `agda/ca30o/`, with their lines in `agda/caf3/inventory/CA30O.tsv`. CA29O, shared modules, the generator, `check.sh`, CI and the pin are unchanged. No other CA30 step is imported.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Two adjacent pages compose to the combined slice, under one fixed question | `Join.join`, `both`; `Right.pages-join`, `accepted-join` | Agda, for every query, start and both lengths |
| The second starts at the returned offset | `Join.after`; `only-adjacent` | Agda; `Controls.not-full`; refused `StartAfterLength` |
| Final flags for zero limit, past the end, and cut with no more rows | `pages-join`, `nothing-wanted`, `nothing-follows` | Agda; `no-length`, `past-end`, `none-left` |
| Reject a changed fuel or equation with the same empty page | `same-query` in `join` | `other-fuel`, `other-equation`; refused `OtherFuel` |
| Compare independent checks with one combined check | `one-by-one`, `all-at-once` and their theorems | `one-by-one-passes`, `other-split`, `false-flags`; `recorded.txt`, `table.txt` |
| Smallest negative control with a passing neighbour | `same-query-neighbour`; `accepted` in both refused files | `refl`; Agda's errors |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA30O/{Join,Right,Controls}` | Verified core | None |
| `clients/CA30O/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca30o/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA30O/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The page isn't changed.** CA29O's `Page` holds its question. So `join` can compare the queries without a further argument, and its result is a page again.

**The first page's flags aren't compared with the second page.** Each page's own check covers them. `join` leaves them out, and nothing in the result depends on them.

**Two checks and not one as the recommended way.** One check saves one row, but can't tell a wrong first page from a right one if its rows are right.

## Left open

A theorem for a list of pages. Pages under a growing fuel, where rows can come in between.
