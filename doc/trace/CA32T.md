# Step CA32T: a reader from the text of a row that was asked for by number (28 December)

Source: `doc/TASK-AGDA-CA32.md`, CA32T (PR 1315), and Tim's request of 28 December, 14:41 UTC. Starting commit `73bb19a98bbc9efd3fbad2466d060bbc55da034a`, which has CA32H and CA32I. Report `doc/reports/REPORT-CA32T.md`. New files only, under `agda/clients/CA32T/`, `agda/test/refused/CA32T/` and `agda/ca32t/`, with their lines in `agda/caf3/inventory/CA32T.tsv`. CA31I, CA31T, CA32H, CA32I, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The common plan fragment | CA32I's `Code`: a finite plan whose results are lists of bits. All definitions take the plan as a `Code` | the types in `Reader` |
| A portable place for a selected row | `Reader.text-of`, `with-text` | `Right.told-right`; `row-one` by hand |
| A typed reader from it in another process | `Reader.restored`, with keys of its own | `from-number`; the second process of `run.py` |
| Transient caches are made again | `Caches`, `fresh`. None is in the text | `fresh-good`, `kept-good`, `numbered-exact` |
| Matching result and suffix through the bridge | CA31T's `from-reply` for each number | `Leads-back`: `shows`, `then`; `Restored`: `first`, `results` |
| Reversed keys, where the number as a place fails | `across`, `one-first` | `crossed`, `wrong-suffix`; refused `NumberIsNoPlace`; `run.py` |
| Bound to the plan, the first decisions and the fuel | CA32I's text | `not-elsewhere`, `no-other-run`; `elsewhere` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA32T/{Reader,Right,Controls}` | Verified core | None |
| `clients/CA32T/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca32t/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA32T/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The text has the place, not the number.** A number means a row only together with the request's keys and their order. The place means the same for every reader of the plan. Rejected: the number and the keys beside the place. The other process would have to compare keys that it doesn't need.

**The number of answers before the row is in the theorem, not in the text.** `passed` says that there is one. It isn't computed from the row's number, since no such function of the number alone exists (`crossed`).

**The other process has keys of its own.** The caches are for its keys, and nothing says that they are the first process's. Rejected: one request for both, which would have hidden that the text doesn't depend on it.

**What the caches are made from is a property beside them,** `Good`, as `Fits` in CA32H. Rejected: evidence inside `Caches`, which the compiled program would carry.

**Records for any function that goes back.** With CA32I's `restore` in the type of a field, Agda's check of the record ran out of 5 GB: it unfolds the reading of a text that it doesn't know. `Comes-back` and `Makes` take the function as a parameter, and the check takes seconds.

**Each reply has a whole text.** Rejected for now: the plan once and a short place for each reply. It is another format, and CA32I's refusal of another plan would need it to be proved again.

## Left open

One text of the plan for many places.
