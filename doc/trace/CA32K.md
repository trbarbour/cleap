# Step CA32K: finding a session by its name (28 December)

Source: `doc/TASK-AGDA-CA32.md` (PR 1315), CA32K. Report `doc/reports/REPORT-CA32K.md`. Base `be9e3a710e05983cd126d2d6187236abf04083e6`, which has CA31S. New files only, under `agda/clients/CA32K/`, `agda/test/refused/CA32K/` and `agda/ca32k/`, and the step's own `agda/caf3/inventory/CA32K.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from an open branch, and nothing from #1313.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Linear session lookup is replaced by a private index | `Index`, `path`, `find`; `Named` | `find-put`, `find-put-other`, `find-drop`, `find-drop-other`, `same-name` |
| Emitted order is preserved | `steps` | `told-same`, `replies-same` |
| Identity freshness | `Named.next`, `Named.fresh-id` | `Stands.under`, `tables-same`; `fresh-again` |
| Charges | CA31S's table, unchanged | `tables-same`, `charge-same` |
| Clear and release behaviour | `on-clear`, `on-release` | `told-same`, `tables-same`; `same-rows`, `last-reference` |
| Lookup is bounded apart from the family-wide update | `find`; `each`, `total` | `searches-short`, `map-small`; the columns of `recorded.txt` |
| Sparse names after many releases | `drop`, `trim` | `map-small`; `sparse-map`; `BranchLeft`; the history "one name of eight stays" |
| Invalid lookups | `find` | `searches-short` for any path; `nobody-there`, `refused-names`; the history "names that nobody has" |
| One large cold family | the same | the history "cold forks" |
| Replies only, and the charge read | `run.py`, ways `k`, `a`, `r`, `e` | `times.txt` |
| Independent model, compiled output, times | `run.py` | `recorded.txt`, `times.txt`, `raw.csv` |
| Smallest negative control and a passing neighbour | `drop-loose`, `new-row`, `short-path` | the three refused files, each with its neighbour |

## Audit of the roots

`CA32K.Index`, `CA32K.Laws`, `CA32K.Named`, `CA32K.Agree`, `CA32K.Small` and `CA32K.Controls`, each at `clients/CA32K/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA32K.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca32k/Main.agda` is the driver, with one postulate for input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA32K/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The place of a session depends on its name only.** Names count up from zero, so a tree over their binary digits stays shallow without any balancing. A balanced search tree was rejected: it needs a proof of its balance and of its order, and gains nothing, since names are never far larger than the number of sessions that were opened. An array was rejected, since it needs a primitive outside the core, or a size that is fixed before.

**Bijective digits.** Zero ends at once, and each other name tells the parity of the name before it. So every path is a name, and no path has a useless end. With ordinary binary digits, zeros at the end would have to be ruled out.

**A branch without a session is removed.** Then the size of the map is a matter of the sessions that are left (`Neat`, `nodes-few`). Leaving empty branches is simpler, but after many releases a pass over all sessions would visit them all.

**The table is CA31S's, and equal to it, not only equivalent.** So all that is known of that table holds here without a proof.

**The comparison is with the list, not from the beginning.** The relation `Stands` says that a map has exactly the sessions of a list. Its field `sums` says it for any number that is added up over sessions, which gives the number of sessions, the references of a new row and the absence of a name, all at once.

**The order of last use isn't kept.** No command reads it. Keeping it would cost a change at each lookup, and the brief asks for the emitted order, which is another matter.

**The number of sessions is kept as a number.** The list counts its sessions before each fork. In the measurement with forks and releases this is what makes it slow.

**`onward` tells zero from other numbers,** as in CA31S, for the table's total and the number of sessions. So neither holds on to earlier sessions in a compiled program.

## Left open

A map for each family, so that a longer index doesn't pass over other families. The rows of the table are still a list.
