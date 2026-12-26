# Step CA25M: changes between successive fuel limits (26 December)

Source: `doc/TASK-AGDA-CA25.md`, CA25M (PR 927), and Tim's request of 26 December, 19:22 UTC. Starting commit `a5558f9c4fc1f028983c2952829f9404ea8a0f84`. Report `doc/reports/REPORT-CA25M.md`. New files only, under `agda/clients/CA25M/`, `agda/test/refused/CA25M/` and `agda/ca25m/`, with their lines in `agda/caf3/inventory/CA25M.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The new suffix from fuel f to f + g, without the earlier answers | `Updates.new-coins`, `follow` | Agda; no other row entered in `recorded.txt` |
| The new status | `Updates.told`; `Right.one-told` | Agda, for all inputs |
| Concatenation, on CA24G's generated change | `Right.news-joined`, `all-joined`, `change-news` | The same |
| Ordering | `Right.news-ordered`, `news-later` | The same |
| Multiplicity | `Right.not-again`, `news-size` | The same |
| A tie that admits two solutions together | `Controls.unit-by-unit`; refused `OneAtATime` | `refl`; Agda's error |
| An empty increment at a cut | `Controls.unit-by-unit`, `empty-is-end`; refused `EmptyIsEnd` | The same |
| A final status change with no new answer | `Controls.unit-by-unit`, `status-needs-news` | `refl` |
| Late updates compared with the full prefix | `Client`, `Right.follow-right`; `TIMED` in `run.py` | Agda; `recorded.txt`, `raw.csv`, `memory.txt` |
| The price of arithmetic and the number of rows both visible | `Work.update-cost`; `Right.news-size`; the two counts | Agda; `recorded.txt` |
| An independent model | `solved`, `updates` in `run.py` | 36,780 requests |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA25M/{Updates,Right,Work,Client,Controls}` | Verified core | None |
| `clients/CA25M/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca25m/Main` | Outside both, input and output | Its postulate `each-line` |
| `test/refused/CA25M/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The client keeps the number of answers, and not a span or the last answer.** The span is found again with a fixed number of operations, and a kept one would need a proof that it belongs to the fuel.

**An update is defined on the span and not as a slice.** A slice of the full list is the reference (`skip`), and goes through all earlier answers.

**For a coin worth 1 nothing is offered.** The search's answers with little fuel aren't the beginning of those with more (`Controls.worth-one`).

## Left open

Queries whose answers aren't a span. There the two limits have to be compared with each price.
