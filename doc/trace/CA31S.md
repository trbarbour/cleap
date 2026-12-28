# Step CA31S: common indexes with a table of entries (28 December)

Source: `doc/TASK-AGDA-CA31.md` (PR 1259), CA31S. Report `doc/reports/REPORT-CA31S.md`. Base `8d47528e70de94abe6a48fcec8694ee81fcbc470`, which has CA31K and CA31L. New files only, under `agda/clients/CA31S/`, `agda/test/refused/CA31S/` and `agda/ca31s/`, and the step's own `agda/caf3/inventory/CA31S.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Common versions are charged incrementally | `extended`, `how-many`, `for-all`; CA31K's `again`, `less`, `entered` | `extended-right`, `for-all-right`, `total-same`, `tables-right` |
| Release at the last reference, cold forks | `release-table` | `told-same`; `last-reference` (`cold-releases`); `SiblingUncounted` |
| The same, hot forks | the same | the same; `last-reference` (`hot-releases`, `grown-releases`) |
| A stale identity is refused, cold and hot | `find` | `stale-has-no-row`; `stale`; `StaleRow` |
| Scan and table on identical histories | `history-by` and CA31L's `history` | `history-same` for all; `run.py`, `recorded.txt` |
| The premises hold: the statements of CA31K and CA31L | `Right` and `Sound` are used as they are | `taken-same`, `told-same` |
| The budget is kept | `growth` with the table's total | `total-within`, `rows-within` |
| Independent model, compiled output, times | `run.py` | `recorded.txt`, `times.txt`, `raw.csv` |
| Smallest negative control and a passing neighbour | `sibling-uncounted`, `old-row-stays` | the three refused files, each with its neighbour |

## Audit of the roots

`CA31S.Counted`, `CA31S.Agree` and `CA31S.Controls`, each at `clients/CA31S/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA31S.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca31s/Main.agda` is the driver, with one postulate for input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA31S/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The table stands beside CA31L's pool, and the commands are CA31L's own.** Only the decisions read the table. So replies, families and identities are equal by the equality of decisions, and no theorem of CA31L is proved again.

**The row of the older index goes as a whole.** CA31L gives the longer index to every member that has the older one, so no reference to it can remain. That needs CA31L's fact that an entry belongs to one family only (`Akin.one-family`). Taking away one reference for each member was rejected: it is one pass over the rows for each of them, and it hides why the row goes.

**The references of the new row are counted once, over the members.** They are not read off the older row, since a member without an index gets the longer one too. `how-many` makes the same choice as CA31L's `given` (`given-asked`), so the two can't differ.

**CA31K's table is used unchanged.** Two operations are new, and both are short: `extended` is CA31K's `without` for one identity, and `for-all` is its `entered` with a number of references.

**The table is brought up to date with each command.** At first it was put off until somebody read it, and the unevaluated work held on to old lists of sessions: 70 MB with 1,024 slots, against 7 MB for the scan. `for-all` and `onward` now distinguish zero from other numbers and say the same in both cases (`for-all-is`, `onward-is`), so a compiled program must have the number. Agda's `primForce` would do the same. It was not taken, since two cases need only `refl`, and no primitive comes into the core. CA31K's table has the same fault, smaller (report, section 5). Its sources are unchanged here.

**The invariant is CA31K's `Right` for the sessions without their families.** The table needn't know families. A table with one row for each family was rejected: after a clear a family has two indexes.

## Left open

The pass over the members at each longer index, which CA31L makes as well to hand it out. The search for a session's name.
