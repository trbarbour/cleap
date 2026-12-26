# Step CA21M: measure partial consumption of payment search (26 December)

Source: `doc/TASK-AGDA-CA21.md`, CA21M (PR 724). Starting commit `c48309a1e6ad5744a1ea54d5d133a3edde6903cf`. Report `doc/reports/REPORT-CA21M.md`. New files only, under `agda/clients/CA21M/`, `agda/test/refused/CA21M/` and `agda/ca21m/`, with their lines in `agda/caf3/inventory/CA21M.tsv`. CA11H, CA15E, CA18B, CA19G, CA19H, the runtime, the generator, shared modules, `check.sh`, CI and the pin are unchanged. Nothing is imported from CA20A, which had not landed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA19G's indexed answers | `Client.payments`, with CA19G's tools and index, ranges off | `Right.list-same`, for all tools |
| CA19H's payment rule, composed locally | `Client.some` | `Right.some-right` |
| Take k and status are correct | `Client.page`, `some` | `Right.some-right`, for every page, target, bounds, budget and fuel; `next-page` |
| k = 0, 1, a middle page and all, with and without status | `PAGES` and `TIMED` in `run.py` | `recorded.txt`, `raw.csv` |
| The reference under identical demand | `Program.paged-from`, `paged-with` | The same pages, printed and compared |
| The rule only for `change` | `Client.payments` has CA18B's `payment` guard built in | Its type |
| Targets 120, 240, 241 with bounds 120 and 60, a short fuel, a weak case | `COUNTED`, `TIMED` | The same |
| Forced nodes and list tails | GHC's counters on `list`, `plain`, `walk`, `search` and `_then_` | `recorded.txt` |
| A deliberately strict consumer | `Client.strictly` | `strictly-same`; told apart by the counts |
| Report when even the first answer forces the entire search | Report, section 3 | The counts |
| Recheck against main after CA20H | Report, section 6 | The same results and counts |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA21M/{Client,Right,Controls}` | Verified core | None |
| `clients/CA21M/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings |
| `ca21m/Main` | Outside both, input and output | Its postulate `each-line` |
| `test/refused/CA21M/*` | Refused | None |

## Decisions, and what was rejected

**A walk of its own that returns the payments alone.** CA19G's walk joins two results by looking at both, so its first payment needs the whole tree. The runtime's search does the same. Neither may be changed here. The new walk uses CA19G's tools and hints, and is proved equal to its list for any tools.

**The status isn't carried along.** With the rule it isn't needed, and it would tie the first payment to the last node again.

**The plain search was added to the comparison,** also one payment after the other. Without it the gain from pruning and the gain from reading on demand can't be told apart.

**`_then_` is this step's own.** It is `_++_` under another name, so that its calls can be counted.

## Left open

The same for CA19G's walk itself and for the runtime's search, which would change shared code. Pages that are asked for in separate requests, without starting again.
