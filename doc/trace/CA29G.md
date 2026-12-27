# Step CA29G: the route of a selected row (27 December)

Source: `doc/TASK-AGDA-CA29.md` (PR 1148), CA29G. Report `doc/reports/REPORT-CA29G.md`. Base `b19ded70933e805712f383c5b68402905aaaf960`, which has CA27P. New files only, under `agda/clients/CA29G/`, `agda/test/refused/CA29G/` and `agda/ca29g/`, and the step's own `agda/caf3/inventory/CA29G.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A route as well as a row and block from CA27P's selected rank | `Route.routed`, `routed-row` | `route-exact`, `label-right` |
| Without enumerating earlier successes | the row comes from `chosen`, and one path is followed | `recorded.txt`: no ends of a search, and as many draws as the path has |
| Replay only the selected assignment against the original plan | `replayed` | `replay-of-success` |
| Respect earlier decisions, charge the original fuel | `fate` gets `δ` and `f` of the request | `decided-before`, `stopped`; `Forgotten` |
| Agreement with the route of CA25F under coverage | | `as-CA25F`; `run.py` |
| The error from treating the assignment as free initial decisions | `Controls.free` | `not-free`, `free-stopped`, `free-neighbour`, `Free` |
| A stopped split | | `stopped`, `stopped-at-once` |
| Equal answer values with different routes | | `different-routes` |

## Audit of the roots

`CA29G.Route`, `CA29G.Exact` and `CA29G.Controls`, each at `clients/CA29G/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA29G.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca29g/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA29G/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The replay is CA20C's `fate`, not a new function.** CA25F's list of successes is defined with it. So the route needs no second account of when a draw is paid for.

**The route isn't put into CA27P's labels.** A label is made before any row is known, and the route's bits depend on the row. A label could hold the keys, but the splits would then be followed twice.

**The result comes from the replay,** not from the block's label. They are proved equal, and one source for route and result can't disagree with itself.

**`with-end` says nothing for a path that fails or halts.** For a selected row that never happens (`route-exact`), and no proof has to be passed at run time.

## Left open

Sharing the replay among rows with a common beginning of their routes.
