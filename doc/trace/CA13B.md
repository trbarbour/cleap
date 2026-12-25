# Step CA13B: the pausing machine with compressed decisions (24 December)

Source: `doc/TASK-AGDA-PARALLEL-502.md`, CA13B. Report `doc/reports/REPORT-CA13B.md`. Code in `agda/clients/CA13B/`, `agda/test/refused/CA13B/` and `agda/ca13b/`. Starting commit `fc30442`. CA11C's trie, CA11F's machine, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A local machine with compressed decisions for each pending item | `Machine` | The core's mode; `run.py check` |
| Frontiers related item by item: fuel, subtree, lookup at every key | `Simulation._∼_` | `CrossedSides`, `RefuelledPause` refused |
| Status and buffered answers preserved | `Simulation._≈_` | `cut-first`; `GivenTwice` refused |
| Simulation of a transition, any quota, successive slices | `step-alike`, `resume-alike`, `slices-alike` | The core's mode |
| Collect and drain | `collect-alike`, `same-session`, `finish-alike` | The core's mode; demands `c`, `t` of the program |
| Equal phases, pending counts, released order with multiplicity, final status | `same-session`, `finish-agrees`, `release-agrees` | `one-by-one` (two equal answers); 1 480 compiled cases |
| Quotas zero and one | `nothing-yet`, `one-by-one` | `refl` |
| A cut before a pause | `cut-first` | `refl` |
| Repeated reads | `read-again`; `Workloads.down` | `forgotten`; `ForgottenStore` refused |
| A split inside a long common prefix | `unsplit`, `split`, `split-done` | `refl` |
| Opposing sibling decisions | `opposed` | `refl` |
| A shared update leaks into a sibling | `Shared`, `shared-loses`, `shared-unseen` | `SharedStore` refused; `run.py fault` |
| Triangle and sparse long paths, frequent releases against one collection | `run.py measure` | `recorded/measured.txt`, `samples.csv` |
| Retained work | `Kept.kept≤`, `pending≤fuel`; `run.py counts`, `memory` | An account from the keys alone; live data |
| The landed lookup unchanged | `Machine` imports `at` and `put` from `CA11C.Compressed` | The diff |
| Whether compression earns its cost here | Report, sections 1 and 7 | |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA13B/{Machine,Simulation,Kept,Controls,Workloads}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA13B/Program` | Executable support | The same | `Agda.Builtin.Strict`, directly and through `CA10F.Program`; `Char`, `String` for requests |
| `ca13b/Main` | Driver, outside both | `--cubical-compatible` | `Agda.Builtin.IO`; one postulate, `interact` |
| `test/refused/CA13B/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The machine is written out again**, and not obtained from one that takes a store as a parameter. CA11F's machine has the list built in and may not be edited here. A parameter would also pass a dictionary at each transition, which would be measured along with the store. The price is a second copy of 30 lines, which the simulation ties to the first.

**The relation says equal lookups**, not that the trie is made from the list. That is all the machine uses, and CA11C proves that an update preserves it. The bound on nodes needs more, so `Kept` carries it separately.

**The relation is computed by recursion on the two frontiers**, not an indexed family, so that matching on it stays inside Cubical Agda's supported matches.

**A session is a list of quotas**, with a release after each. It covers one-shot use, zero quotas and any interleaving of the two.

**The bound counts items one by one.** Agda can't see sharing in memory. Lists share their tails between pending items and tries copy paths, so the bound says nothing about the ratio of live memory. The report shows where that matters.

**The runtime's loops take the machine as a record** and call it once for each slice, so that both machines run in the same loop.

## Left open

A store that shares what pending items have in common, as lists do. Which store to choose for a tree whose shape isn't known.
