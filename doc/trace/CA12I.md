# Step CA12I: one descent for the lookup and both new states (24 December)

Source: `doc/TASK-AGDA-AFTER-488.md`, CA12I (PR 502). Report `doc/reports/REPORT-CA12I.md`. Code in `agda/clients/CA12I/`, `agda/test/refused/CA12I/` and `agda/ca12i/`. Starting commit `358a91a`. The landed trie, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| One descent: a decision, or a reusable path for two states | `Descent.descend`, `fill` | `Controls.both-made` |
| Lookup and both update equations, inner terminals, empty key | `Equations.reads`, `same-lookup`, `same-update` | The core's mode; `empty-key`, `inside`, `inside-decided` |
| Sibling isolation, parent unchanged | `own-decision`, `parent-elsewhere`, `siblings-elsewhere` | The core's mode; `CrossedSuccessor` refused |
| Ordered search agreement, every fuel | `Agreement.one-result` | The core's mode; `run.py check` |
| No branch on a hit | `on0`, `on1` keep `found` | `run.py stack`: no heap for 200 hits |
| Unused sibling not forced by a head-only observation | `fill` only where a side is searched | `run.py entries`, requests `u1`, `t1` |
| Descents, nodes, retained context, allocations apart | `Count.along`, `descents`; `run.py stack`, `memory` | An independent account, 18 cases; GHC's entries |
| Against two inserts on chains, triangle, long sparse keys, join and observation fixed | `run.py measure` | `recorded/` |
| Prefix overwrite; leaking sibling | `put-above`, `root-above`; `leaking` | `ForgottenBelow`, `LeakingSibling` refused |
| Where the path costs more | Report, sections 5 to 7 | `Count.no-call-saved` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA12I/{Descent,Equations,Agreement,Controls,Count,Workloads}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA12I/Program` | Executable support | The same | `Agda.Builtin.Strict`, through `CA10F.Program`, to sum answers |
| `ca12i/Main` | Driver, outside both | `--cubical-compatible` | `Agda.Builtin.IO`; one postulate, `interact` |
| `test/refused/CA12I/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The path is written on the way back**, and not on the way down as a zipper. A zipper runs in constant stack, but writes a cell at each step before it is known whether the key is decided. The brief asks that a hit builds nothing. The price is the stack, which the report measures.

**A path is data**, and not a function from a value to a trie. So its cells can be counted, and mutants of it can be written.

**The equations say equality of tries**, not of lookups. It holds, and it lets the search agreement go through without a relation between states.

**`Reads` is computed from the answer**, not an indexed family. Matching on the family gave a warning that Cubical Agda can't transport such a match, and warnings are fatal.

**`twins` is kept as a comparison** although it makes both states at a miss. It shows what a real single pass would do.

**Six searches are written out**, not one that takes a store as a parameter, so that no dictionary is passed at run time in one way and not in another.

## Left open

A path that is shorter than its key, in another store. A type that ties a path to the trie it came from.
