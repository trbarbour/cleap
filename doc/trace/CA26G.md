# Step CA26G: the rows that are newly settled with more fuel (26 December)

Source: `doc/TASK-AGDA-CA26.md`, CA26G. Report `doc/reports/REPORT-CA26G.md`. Base `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b`. New files only, under `agda/clients/CA26G/`, `agda/test/refused/CA26G/` and `agda/ca26g/`, and the step's own `agda/caf3/inventory/CA26G.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| For CA24L at `f` and `f + g`, the positions that change from halted to won or lost | `Update.updates` | `change-means`, `change-there`, `change-once` |
| A sparse update specification that gives the new fates | `Update.Change`, `patched` | `new-results`, `new-table` |
| A longer halted route is not a settled fate | `settled`, `out-of-fuel`, `longer` | `no-progress`; the refused file `AnyChange` |
| No second full table | `stops`, `new-ends`, `spots` | `recorded.txt`: no assignment is followed |
| Skip whole unchanged subtrees, against filtering both tables | `further` | `further-stops`; `run.py`, engines `s`, `r`, `b` |
| Opposing draw orders, no progress, repeated keys, a single late winner | | `last-unit`, `no-progress`, `repeated`, `late-steps`, `only-winner` |
| Smallest negative control and a passing neighbour | `any-change`, `path-numbers` | `not-any-change`, `not-path-numbers` and their neighbours |

## Audit of the roots

`CA26G.Update`, `CA26G.Exact` and `CA26G.Controls`, each at `clients/CA26G/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA26G.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca26g/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA26G/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**Keep the stopped paths, not the old table.** The table has a row for each assignment. The paths are what the next units need, and finished parts of the tree drop out by themselves.

**Numbers from the route, not from the rows.** Making each row and looking for it in the table would need the table. `spots` adds powers of two along the request.

**One function with the wanted kinds as an argument,** so that updates, longer routes and only the winners share one proof.

**The order of the paths.** Sorting by number would cost time that some clients don't need, and hides which rows belong together.

**Three statements about membership, beside one equation.** `sparse` is an equation between lists and gives order and multiplicity. The statements about the two tables are what a client reads.

## Left open

Numbers for a page only. One pass that gives updates and stopped paths together. Updates in the order of the request.
