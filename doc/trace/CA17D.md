# Step CA17D: compressed stores for the choices that wait (25 December)

Source: `doc/TASK-AGDA-ROUNDS.md`, CA17D (PR 584). Report `doc/reports/REPORT-CA17D.md`. Starting commit `8aa4ec4`. New files only, under `agda/clients/CA17D/`, `agda/test/refused/CA17D/` and `agda/ca17d/`, and `agda/caf3/inventory/CA17D.tsv`. It imports landed modules only. CA11C, CA13B, CA14G, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. The landed compressed store in a private version of `Keep` | `Machine`, with CA11C's `at` and `put` and CA13B's `Item` | `Same`; no import of CA17B |
| R2. Pending and deferred items related pointwise: subtree, residual price, lookups | CA13B's `_∼_`, `_∼ʷ_`, `_≈_`, `_≈ˢ_` | `OtherPrice`, `ForgottenStore` refused |
| R3. The relation survives decided reads and deferral | `advance-alike` | `fixed`, `read-again`, `both-wait` |
| R4. It survives the opening of both children | `opened-alike`, `raise-alike`, `tick-alike` | `split`; the compiled faults |
| R5. It survives collection and repeated requests at unit growth | `ask-alike`, `collect-alike`, `same-chunks` for any growth | `one-by-one` |
| R6. Chunks and residual order equal, zero quota included | `same-chunks`, `same-counts` | `zero-quota`, `stays-put`; demand `t` of `run.py check` |
| R7. A decision already fixed, sibling leakage, a repeated key in a later round | `Controls` | `fixed`; `sibling-leaks`, `SharedStore` refused; `late-answers`, `forgotten` |
| R8. Retained versions on long common prefixes, separate keys, the generated triangle | `Workloads` (`deep`, `wide`), member `t` | `recorded/memory.txt`, `recorded/measured.txt` |
| R9. Peak waiting count against live data, with a case for the lists | `close` with a stem; CA14G's `hidden` | Report, sections 1, 6 and 7 |
| R10. First answer and complete consumption | Demands `1` and `v` | `run.py measure`, `memory` |
| R11. Identical demand by the same operation | `Program.Loops`, one `ask` in one record | Report, section 5 |
| R12. No new opening algorithm, no change of the public engine type | `Program.Engine` is private | The diff |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA17D/{Machine,Same,Client,Size,Workloads,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA17D/Program` | Executable support | `--safe --cubical-compatible` | `Agda.Builtin.Strict`, characters and strings; no core module imports it |
| `ca17d/Main` | Driver, outside both | `--cubical-compatible` | `Agda.Builtin.IO`; one postulate, for input and output |
| `test/refused/CA17D/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**A relation, not a function between the states (R2).** A function from tries to lists would have to choose an order of the decisions, which the trie forgets. Equal lookups at every key is what the search needs, and it holds between a trie and any list with these decisions.

**The relation has no premise that the waiting key is open (R2).** The machine opens a choice only if it was open, but the simulation doesn't need that: an update puts the new decision over an old one on both sides. `too-early` shows that a store which has the key already gives no other answers.

**Waiting items keep the old store (R4).** The two new ones are made at the opening. Making them at the deferral would hold two versions for each choice that waits.

**CA14G's theorems are carried over, not proved again (R5).** `accounted`, `complete`, `in-reach` and the rounds follow by rewriting with `same-chunks` and `ticks-alike`.

**One family of trees with the keys as a parameter (R8, R9).** So the shape, the count of what waits and the answers are the same, and only the keys differ. The keys are one list for the whole tree. If each place in the tree made its own, their memory would hide that of the stores.

**The count of nodes by item is proved, sharing is measured (R9).** A theorem about shared cells would need a model of the heap. The closed counts `copied-*` say what each update makes.

## Left open

A store whose versions share more between siblings, or one that copies only when a waiting choice has its turn. The threshold between 10 and 60 choices. Offering the store by name, which is Tim's decision.
