# Step CA25F: the k-th success in the order of the request (26 December)

Source: `doc/TASK-AGDA-CA25.md`, CA25F. Report `doc/reports/REPORT-CA25F.md`. Base `a5558f9c4fc1f028983c2952829f9404ea8a0f84`. New files only, under `agda/clients/CA25F/`, `agda/test/refused/CA25F/` and `agda/ca25f/`, and the step's own `agda/caf3/inventory/CA25F.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Count winning rows with a specified request prefix | `Select.counted` | `prefix-count`, `prefixes`; `run.py`, engine `c` |
| Use those counts to select the k-th success | `kept`, `total`, `pick` | `pick-list` |
| Without building preceding rows | | `recorded.txt`: no row followed, the solver not entered |
| Equality to filtering CA24L's table: refusals, order, multiplicity, fate | `Exact.successes`, `won-row` | `exact`, `hits-are`, `all-counted` |
| Opposing second draws | `gaps` | `in-order`, `by-path-differs`, `whole` |
| Cut, repeated keys, the last success | | `stopped`, `three-ends`, `repeated`, `whole`, `wide-ends` |
| Compare with filtering an explicit table | `run.py`, engine `t` | `times.txt`, `raw.csv` |
| Use CA23P only where the orders agree | `same-as-path` | `not-by-path`; `run.py`, engine `p` |
| Smallest negative control and a passing neighbour | CA23P's number; `as-decided` | `not-by-path`, `not-as-decided` and their neighbours; the refused files |

## Audit of the roots

`CA25F.Select`, `CA25F.Exact` and `CA25F.Controls`, each at `clients/CA25F/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA25F.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca25f/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA25F/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**Paths first, then the request.** Counting by a new pass through the tree for each prefix was rejected: it needs a second kind of decision that still pays, and one search for each key. The paths hold all that is needed.

**The search runs with the caller's decisions only.** A chosen bit that is added to the decisions makes a paid draw free. The control `as-decided` shows the smallest case.

**Powers of two on each path, one dropped at a time.** To count the open keys again at every step was rejected as a waste. That the sizes stay right is `next-weighed`.

**The table as the specification.** It has each row once and in order, so equality of lists says all of it: order, multiplicity, route and result. A permutation would have left the order out.

## Left open

The way back from a row to its number. The index of the open keys. Selection that stops the search early.
