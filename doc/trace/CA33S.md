# Step CA33S: remembered clears over the map of families (29 December)

Source: `doc/TASK-AGDA-CA33.md` (PR 1378), CA33S. Report `doc/reports/REPORT-CA33S.md`. Base `881f1fa227d1d0279b638cf28098b3662df3754a`, which has CA33K and CA33L. New files only, under `agda/clients/CA33S/`, `agda/test/refused/CA33S/` and `agda/ca33s/`, and the step's own `agda/caf3/inventory/CA33S.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Apply version-bound wishes through the family index | `Wishes`, `settle`, `by-wish`; `by-family` and `handed-out` are CA33K's | `Shows`, `settle-same` |
| Prove equivalence to the scan policy | `command-same` | `told-same`, `charge-same`, `alongside` |
| Verify last-release accounting | `on-leave`, `holders-by`, `Asks.many` | `accounted`, `nothing-left-over`; `RowBefore` |
| Under interleaved use and replacement | `forget`, `forget-all` | `step-spent`, for each command after any history; `in-turn`, `UseIgnored` |
| Measure retained wishes separately | the demands `n` and `q` of `Program` | `wishes-few`; the last table of `times.txt` |
| Independent model, compiled output, matched demand, times | `run.py` | `recorded.txt`, `times.txt`, `raw.csv` |
| Smallest negative control and a passing neighbour | `two-share` | the three refused files, each with its neighbour |

## Audit of the roots

`CA33S.Wished`, `CA33S.Counted`, `CA33S.Shared`, `CA33S.Settled`, `CA33S.Agree`, `CA33S.Accounting` and `CA33S.Controls`, each at `clients/CA33S/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA33S.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca33s/Main.agda` is the driver, with one postulate for input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA33S/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**Wishes stand under the version first, then under the session.** The other way round, each clear would have to look for all sessions of a version. With the version first, a replaced version goes with all its wishes in one step.

**The number of wishes stands beside them.** To count the map each time costs a walk for each clear, which is what this step removes. `Shows.parts-once` ties the number to the parts.

**Keepers are a difference.** To keep them as a number of their own was rejected: forks, lookups, clears and releases would all have to change it. The ledger already counts holders.

**The content comes from the session that asks or goes.** The scan takes it from the first holder in the list. A map has no such order, and a search for any holder would cost a walk along the family. All holders have the same content, and the proof needs only that (`Content`).

**The common part is described, not computed twice.** The list and the map join the parts in different orders. A proof that `common` is associative and commutative was weighed. It is shorter to say what the result is, and that only one part can be it (`Reads`, `only-one`).

**The common part isn't kept in the nodes.** It would help only when all wish for parts that lie apart, and each change of a wish would pay for it. The report has the cost.

**Accounting is stated for every state, not for one release.** `last-one-goes` of CA33L says what a release does if its premises hold. `nothing-left-over` says that no history leads to a state in which places wait.

**The wishes are made up after each command** (`with-asks`), as CA33L found necessary.

## Left open

A common part in each node, if wishes that lie apart turn out to be usual. A bound on the nodes of the maps of wishes, as CA33K has for sessions.
