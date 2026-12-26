# Step CA21L: the keys of a guard, gathered with an index (26 December)

Source: `doc/TASK-AGDA-CA21.md`, CA21L (PR 724). Starting commit `c48309a1e6ad5744a1ea54d5d133a3edde6903cf`, from before CA20F and CA20H landed. Report `doc/reports/REPORT-CA21L.md`. New files only, under `agda/clients/CA21L/`, `agda/test/refused/CA21L/` and `agda/ca21l/`, with their lines in `agda/caf3/inventory/CA21L.tsv`. CA19F, CA19G, the runtime, the generator, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Start at CA19F's collection of all draws | `Distinct.keys-indexed`, on `keysᴱ` | `Distinct.same-keys` |
| A private indexed alternative | `Distinct.gather`, with CA19G's landed `Index` | `gathered` |
| The occurrence and the order that the solver uses | Each key at its **last** place, as `distinct` keeps it | `same-distinct`: equal lists; `Controls.last-places` |
| Equal lists, or a reindexing | Equal lists, so no reindexing | `same-distinct`, `same-keys` |
| Equal ordered outputs and status | `Use.quick-indexed`, `whole-indexed` | `Right.same-quick`, `same-whole`; `answers-indexed`, `outcome-indexed` |
| The same evidence for skipped work | The same list goes to `status-known` | `Right.told-same`, `told-indexed` |
| Count comparisons, building the index and looking things up | `run.py`: entries of `among`, `insert`, `find`; bits by `sameID` | An account in Python, for each list; `recorded.txt` |
| Different, repeated and interleaved keys | `Keys`: all different, side by side, in turn | `recorded.txt` |
| The landed example with a dependent draw | CA19F's `weighed-in` and `bundle` | `Controls.repeated`, `bundle-pays`; `run.py` |
| Refuse an index that takes siblings for one | `Controls.gather-by parent` | `siblings-merged`; refused `SiblingsMerged` |
| Refuse one that changes what a position means | `Controls.at-first-places` | `renumbered`; refused `FirstPlace` |
| The cost for small inputs | `run.py measure`: lists from one key on | `raw.csv` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA21L/{Distinct,Use,Right,Controls}` | Verified core | None |
| `clients/CA21L/Program` | Executable support | `Char`, `String` for requests; `_*_` for a sum over positions |
| `ca21l/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA21L/*` | Refused | None |

## Decisions, and what was rejected

**The last place, and not the first.** The brief speaks of the first occurrence. CA19F's `distinct` goes from the right and keeps the last. The solver's unknowns are positions in that list, so the landed order was kept. Keeping the first places would be sound too, with a renumbering to carry through every proof, for no gain.

**An index with nothing in it but presence.** `Index ⊤` answers one question, whether a key was kept. The solver's own index, from a key to its unknown, is built afterwards from the finished list, because an unknown's number is known only then.

**The two uses are separate.** `whole-with` takes the list and says whether the solver has an index, so that each can be counted and measured alone.

**The result of `gather` is a data type.** A record or a pair could be made once for each part that is used, as steps CA19H and CA21K found.

## Left open

Adoption. CA20F's shorter list, of the sum's keys, can be gathered in the same way: `same-distinct` holds for any list.
