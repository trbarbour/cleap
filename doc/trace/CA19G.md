# Step CA19G: hints found once (25 December)

Source: `doc/TASK-AGDA-CA19.md`, CA19G (PR 653). Starting commit `c353322ba229bb862f5ac0eda121e833d5f614bd`. Report `doc/reports/REPORT-CA19G.md`. New files only, under `agda/clients/CA19G/`, `agda/test/refused/CA19G/` and `agda/ca19g/`, with their lines in `agda/caf3/inventory/CA19G.tsv`. CA15E, CA18B, the runtime, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| An index from decision keys to unknowns | `Index.index` | |
| Lookup agreement including misses | `lookup-right`, `tells-right` | Agda, core |
| Reusable range summaries, computed before the search | `Summary.summed`, `Tools.summaries` | `kept-right`, `bits-right` |
| A reused range stays valid after a decision | `after-decision`, `still-good` | Agda, core |
| The two changes separately and together | `Tools.tools`, engines `p`, `i`, `s`, `b` | `tools-agree`; `run.py` |
| The guard reader unchanged | `Payment` uses CA18B's `payment` | `asked-right` |
| Targets 120, 240, 241 at 120 and 60, a small losing case, a weak guard | `CASES` in `run.py` | `recorded/measured.txt` |
| Construction, lookups, propagation and status charged | Fuel 0; demands `a` and `v`; profile | Report, section 4 |
| Ordered outputs at low and sufficient fuel before timing | `run.py check` | 5,299 requests |
| Stale range and key collision controls | `Controls.stale-disagrees`, `colliding-disagrees` | Refused `StaleRange`, `CollidingKeys` |
| Retained memory | `run.py memory` | `recorded/memory.txt` |
| No conclusion from node counts | Report uses times, allocation and live data | |
| Seven interleaved rounds, a warm-up, raw samples | `run.py measure` | `recorded/samples.csv` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA19G/{Index,Summary,Tools,Right,Payment,Controls}` | Verified core | None |
| `clients/CA19G/Program` | Executable support | `Agda.Builtin.Strict` through CA17D's reader of requests; `Char`, `String` |
| `ca19g/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA19G/*` | Refused | None |

## Decisions, and what was rejected

**The search takes its discovery as an argument.** Four copies of the search would have made a difference in time hard to assign. The landed search is measured beside them, because the shared text isn't the landed one.

**The result is a data type.** Agda compiles a match on a record as a projection for each field used, and each repeats the search. That would have been charged to the discovery.

**The index is a tree of bits.** A sorted list or a hash would need an order or a collision argument. In a path of bits two different keys never meet.

**The status stays CA15E's.** Replacing it would change the contract that is compared. Its cost is reported on its own.

**The program is measured with and without the status.** Either alone would have hidden half of the result.

## Left open

The runtime's lookup along the path, which is now the largest part. A status rule for sums other than this payment.
