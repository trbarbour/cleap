# Step CA32R: certified zeros together with the tighter upper limit (28 December)

Source: `doc/TASK-AGDA-CA32.md`, CA32R (PR 1315), and Tim's request of 28 December, 14:41 UTC. Starting commit `e391fb57d324871a2e0b74b87bf5825f4abbdd93`, a main that holds CA32D (PR 1333) and CA32E (PR 1322). Report `doc/reports/REPORT-CA32R.md`. New files only, under `agda/clients/CA32R/`, `agda/test/refused/CA32R/` and `agda/ca32r/`, with their lines in `agda/caf3/inventory/CA32R.tsv`. CA31D, CA31R, CA32D, CA32E, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Certified zeros with the larger discount | `Combined.start`, `many-bounds` | `never-paid`; `table`, `one-solve-less` |
| All predecessors and a greedy subset | The parameter `which`, with CA32D's `all-earlier` and `if-gaining` | `better-chosen`; `recorded.txt` |
| Against CA31R on the grid, ring and parity controls | `four-ways` | `table`, `around`, `parity`; refused `OldLimit`, `Parity` |
| Safety for every subset | `Around.around` | `union-around`, `union-known`; 8,197 families |
| Solves and ledger reads measured | `run.py` | `recorded.txt`, `times.txt` |
| A losing case | | `one-solve-lost`; ten bits and parity in `recorded.txt` |
| A fresh main with every prerequisite, and the actual theorem domains | `zeros-sound` gives CA31D's `Sound`, which `many-enclosed` asks for | `Right.agda`, without a new premise |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA32R/{Combined,Behind,Right,Controls}` | Verified core | None |
| `clients/CA32R/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca32r/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA32R/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**CA31R's questions first, and CA32D's triples only when there are none left.** So the two clients solve the same as long as both ask, and "never behind" can be proved. Rejected: CA32D's triples first or instead. That was tried, and falls behind (`falls-behind`, refused `ManyFirst`).

**A theorem about two clients that differ in their limits only.** CA31R has such a proof for its own pair of clients, tied to CA31E's. Here it is stated for any ledger, questions and limits, so a later limit needs one line. Rejected: a copy for this pair.

**The two clients start from the same ledger, with the same zeros.** Rejected: a claim against CA31R without zeros. A zero can change the plan, and CA32E left that open too. The comparison found no family that contradicts it.

**CA32E's round of hints is left out.** Zeros take the place of most hints, and without that round the client with no zeros is CA31R's as it is. Rejected: hints as a further parameter, which this brief doesn't ask for.

**The last triples come in one go.** Rejected: one for each block and then a new look, which reads the ledger again for each. The caller's looks stop the client anyway once the limits meet.

## Left open

That zeros never cost solves and never widen the last limits. A stopping rule for the last triples that weighs what one more can bring.
