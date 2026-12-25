# Step CA14G: depth-first search with a limit that is raised (25 December)

Source: Tim's question of 25 December (a hybrid search such as iterative deepening, that demands some results and then more if needed) and the answer "yes" to a study. There is no brief file. Report `doc/reports/REPORT-CA14G.md`. Starting commit `8165e17`. New files only, under `agda/clients/CA14G/`, `agda/test/refused/CA14G/` and `agda/ca14g/`, and `agda/caf3/inventory/CA14G.tsv`. It imports landed modules only. Shared modules, `check.sh`, CI, the pin and the default search are unchanged. The name CA14G is the first free one after the briefs CA14A to CA14F, and the content doesn't overlap theirs.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. Some answers on demand, and then more | `Keep.ask`; `Demand.requests` | `ask-is`; `one-by-one`, `too-little` |
| R2. A cheap answer isn't hidden by a large tree to its left | The limit | `in-reach`; `quick` against `slow`; `run.py stopped` |
| R3. No occurrence lost or given twice, whatever the pauses and limits | `Bands`, both machines | `accounted`, `complete`, `band-prices`, `together`; `equal-values`; `OldAnswer` refused |
| R4. A truthful end: no claim of absence while something waits | `Keep.finished`, `Again.seen` | `over-status`, `next-round`; `StillWaiting` refused |
| R5. Keeping compared with restarting, for the same answers | `same-rounds` | `run.py check`: all engines against one account |
| R6. Work of both | `Counts` | `keeping-costs`, `repeating-costs`; `chain-repeats`, `full-repeats`; transitions of the compiled program against a walk |
| R7. Memory of both | `waiting≤power`; `run.py memory` | `full-waits`; live data |
| R8. The default and shared code unchanged | Files of its own | The diff |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA14G/{Machine,Bands,Rounds,Counts,Demand,Workloads,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA14G/Program` | Executable support | The same | `Agda.Builtin.Strict`, directly and through `CA10F.Program`; `Char`, `String` for requests |
| `ca14g/Main` | Driver, outside both | `--cubical-compatible` | `Agda.Builtin.IO`; one postulate, `interact` |
| `test/refused/CA14G/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**What may be limited: the price, not the transitions (R2).** A limit on transitions is CA11F's quota. It pauses the same depth-first order, so it doesn't reach a cheap answer on the right any sooner. The price is what the fuel already counts, so each round has `Kics.Runtime.search` as its reference.

**What waits is the open choice, not its two sides.** CA12A sends both sides to the next layer. One record for each open choice is half as many, and its key isn't looked up again. This makes `no-repeat` an equation without a remainder.

**Restarting is silent by a second counter, not by comparing answers (R3).** Equal values can be different occurrences, so a comparison of values would lose some. Collecting everything and dropping as many as were given before fails too, since a higher limit doesn't only append (CA10E).

**One account for both, and not a simulation of one by the other (R5).** `Bands` has no machine. Each machine is proved against it, so the equality of the two is a corollary, and so is changing from one to the other.

**The growth of the limit is a parameter of `ask`** and not fixed, since restarting needs growth on chains and suffers from it on bushy trees. The measurements then show that keeping doesn't need it.

**In the measured program the size of the tree is part of the state of a restart.** Otherwise the compiler could notice that each round builds the same tree, and hold it. The live data of 0.04 MB show that it doesn't.

**Emptiness is defined by recursion**, not as an equation with `[]`, so that matching on it stays inside Cubical Agda's supported matches.

## Left open

Changing over by itself when too much waits. Raising the limit piecemeal, for a client that must respond quickly. Compressed decisions in what waits. A search that shares its time between depth first and the limit, so that neither shallow nor deep answers are out of reach.
