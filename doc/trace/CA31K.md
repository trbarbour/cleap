# Step CA31K: a table of entries instead of a scan (28 December)

Source: `doc/TASK-AGDA-CA31.md` (PR 1259), CA31K. Report `doc/reports/REPORT-CA31K.md`. Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7`, which has CA30K. New files only, under `agda/clients/CA31K/`, `agda/test/refused/CA31K/` and `agda/ca31k/`, and the step's own `agda/caf3/inventory/CA31K.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private table of identity, reference count and places | `Row`, `Table` | `Right`, `tables-right` |
| It replaces the repeated charge scan | `told-by`, `roomy-by`, `shared-row` | `told-same`; `recorded.txt`, the searches |
| Equal to the original distinct charge for every reachable history, under a fixed policy | `history-by` | `total-same`, `total-is-charge`, `sum-is-charge` |
| Fresh identities and replies preserved | `told-by` uses CA30K's commands | `history-same` |
| Last release preserved | `less-in` | `less-right`; `last-reference` |
| Clear while shared | `cleared-by` | `cleared-same`; `clear-shared` |
| Failed growth | `grown` | `looked-up-same`; `failed-growth`, `growth-forgets` |
| Dropping the last reference | `less-in`, a row can't hold zero references | `less-same`; `last-reference`; `GivenBackEarly` |
| A stale identity | `find` | `stale-has-no-row`, `stale`; `StaleRow` |
| Lookup and update counted separately, 1, 32 and many slots | `run.py`, `counted` | `recorded.txt`; `rows-within` for one pass |
| Independent model, compiled output, times | `run.py` | `recorded.txt`, `times.txt`, `raw.csv` |
| Smallest negative control and a passing neighbour | `uncounted`, `not-put-back`, `each-gives-back` | the three refused files, each with its neighbour |

## Audit of the roots

`CA31K.Table`, `CA31K.Rows`, `CA31K.Same` and `CA31K.Controls`, each at `clients/CA31K/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA31K.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca31k/Main.agda` is the driver, with one postulate for input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA31K/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The table stands beside CA30K's pool.** Sessions keep their entries as values. A pool whose sessions hold only identities, with the places in the table, was rejected: it needs a proof that no reference dangles, and replies would then depend on the table.

**The commands are CA30K's own functions.** Only the decisions read the table: whether the wanted places fit, and whether somebody else has the entry. So replies, names and identities are equal by the equality of decisions, and no proof about replies is repeated.

**A row counts the other references.** With a plain count a row with zero could be written down, and each use would have to say what it means. Here the last reference and an earlier one are two cases of one match.

**The invariant is about looking up.** For each identity, the table says what the sessions say, and no identity has two rows. An invariant that lists the rows in the order of the sessions was rejected, since each lookup changes that order.

**The total is stored.** Each comparison with the budget reads it. The sum over the rows would need no proof of its own, and would cost one pass over all rows.

**The table is brought up to date with each command** (repair of 28 December, base `262f7aee4ff21f2dda7a65d6dfa0e3003e10a8f5`). Put off, it held on to old lists of sessions (report, section 5). `settled` has two cases that say the same (`settled-is`). A row needs no such care: its number of references is a literal zero when it is made.

**A list of rows, no search tree.** An operation is one pass over at most as many rows as slots. A tree would need an order on identities and a proof that it is kept, and the search for a session's name is a pass over the sessions anyway.

## Left open

A policy still gets a list of all entries, and that list is made with a search for each. It could be read off the table if a policy didn't depend on the order of last use.
