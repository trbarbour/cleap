# Step CA27H: prices in a tree of sessions (27 December)

Source: `doc/TASK-AGDA-CA27.md`, CA27H (PR 1016), and Tim's request of 27 December, 01:54 UTC. Starting commit `d4b040b4e08da41f331411834f5893cb8300a5ec`. Report `doc/reports/REPORT-CA27H.md`. New files only, under `agda/clients/CA27H/`, `agda/test/refused/CA27H/` and `agda/ca27h/`, with their lines in `agda/caf3/inventory/CA27H.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A finite tree of sessions forked from immutable snapshots | `Forks.Forks`, `charges`; `Bound.replies-same` | Agda, for all trees |
| Repeated pricing bounded by the branches that first demand a block | `Bound.by-lines`, `block-by-lines`, `first-only`, `never-below` | The same; 50,240 requests in `recorded.txt` |
| The bound collapses on a line | `Bound.line-same`, `line-ends`, `line-once` | Agda |
| Arbitrarily many charges after a cold fork | `Bound.fan-exact`; `Controls.cold`, `no-limit`; refused `ColdFork` | Agda; Agda's error |
| Compared with a fork after warming | `Bound.warm-free`; `Controls.warmed`, `cold-status`; refused `CutIsWarm` | The same |
| Preparation charged too | `Bound.warm-first` for the warming; `solved` in `run.py` for the conditions | Agda; the counts in `recorded.txt` |
| What physical sharing would require | Report, section 6 | An argument |
| An independent model | CA24I's `served`, for each line; `expected` in `run.py` | `recorded.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA27H/{Forks,Bound,Controls}` | Verified core | None |
| `clients/CA27H/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca27h/Main` | Outside both, input and output | Its postulate `interact` |
| `test/refused/CA27H/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**CA25G's marked session is used as it is.** One theorem about one request, `answer-follows`, carries the whole tree.

**The bound is proved for any additive measure of the marks,** so the number of all blocks and the number of one block are two uses of one proof.

**Lines are counted, and not requests.** Requests on one line don't add prices.

**No sharing session was built.** The brief asks what it would need.

## Left open

A theorem on the number of solved blocks. A session that holds its prices.
