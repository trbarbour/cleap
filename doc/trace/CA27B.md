# Step CA27B: when one path asks for every open key (27 December)

Source: `doc/TASK-AGDA-CA27.md`, CA27B (PR 1016). Starting commit `d4b040b4e08da41f331411834f5893cb8300a5ec`. Report `doc/reports/REPORT-CA27B.md`. New files only, under `agda/clients/CA27B/`, `agda/test/refused/CA27B/` and `agda/ca27b/`, with their lines in `agda/caf3/inventory/CA27B.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Generated chains of independent `upTo` draws and one terminal test | `Chains.Chain`, `Chain-offer`; `change` and `wider` for all arguments | Agda |
| When one path encounters every open draw key | `Numbers.Along`, `sum-asked`; `Right.All-used` for all draws | Agda |
| Fresh disjoint names | Not needed: the path takes one side at every key, and the lists have each key once | `Numbers.upTo-along`, for any names |
| The longest draw routes | `Numbers.go-on`, `upTo-goes-on` | Agda |
| Preset decisions | `Right.sum-paid` for any; `Chains.after-decisions`; the limit in `Controls.stopped` | Agda |
| The lower bound on exhaustion fuel, connected to the price in CA19F and CA20F | `Path.paid`; `Right.sum-knows`, `draws-know`, `CA19F-knows`, `unknown-is-cut` | Agda; `run.py` |
| Break it with a branch-specific draw | `Controls.branching`; refused `Dependent` | Agda; `run.py` |
| Break it with an early guard | `Controls.behind-the-test`; refused `BehindTest` | Agda; `run.py` |
| Where translation or pruning restricts the theorem | Report, section 6 | |
| A passing neighbour | `branching-less`, `below-the-price`, each `accepted` | Agda |
| An independent model | CA18B's account, and a walk of all ways that counts keys | `run.py`, `recorded.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA27B/{Path,Numbers,Right,Chains,Controls}` | Verified core | None |
| `clients/CA27B/Program` | Executable support | `Char`, `String` for requests |
| `ca27b/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA27B/*` | Refused | None |

## Decisions, and what was rejected

**The bound is about a tree and a path**, without a word on solvers. The search that ends is the ordinary one, so nothing about pruning can enter.

**Asking and not counting.** Counting the keys on the longest way needs names that are all different, and then a second proof that the count is the price. "The path asks for each listed key" needs neither.

**The condition is on the numbers at the test**, and not on the syntax of the draws. `upTo` is one shape that meets it. The program's shape decides only that its numbers are such.

**The price isn't refined for dependent draws.** An exact price for them is the longest way, which takes a walk of the tree.

## Left open

A cheap exact price for dependent draws. The same bound for tests in other places than the end.
