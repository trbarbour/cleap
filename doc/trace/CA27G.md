# Step CA27G: one index for many selections in the order of the request (27 December)

Source: `doc/TASK-AGDA-CA27.md` (PR 1016), CA27G. Report `doc/reports/REPORT-CA27G.md`. Base `d4b040b4e08da41f331411834f5893cb8300a5ec`. New files only, under `agda/clients/CA27G/`, `agda/test/refused/CA27G/` and `agda/ca27g/`, and the step's own `agda/caf3/inventory/CA27G.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A reusable index for many request-order selections | `Index.Session`, `opened`, `ask` | `opened-sound`, `ask-sound` |
| CA23P as a guide to counting open names | `from-index` and `start` reused; `first-open` | `winning-paths`, `marks-right` |
| Cache prefix counts or residual path sets only when requested | `Place`, `Cell`, `later` | `grows`; `run.py`, engine `h` |
| Each lookup agrees with fresh selection for arbitrary histories | `after`, `answers` | `as-fresh`, `all-as-fresh`, `from-table` |
| Repeated names, preset bits | | `repeated`, `shared-place`, `preset` |
| Crossed tree order, indices out of range | | `in-order`, `any-order`, `two-lines` |
| Count retained entries | `weigh`, `held-by` | `grows`, `one-line`, `two-lines`; `recorded.txt` |
| Count path scans for neighbouring, repeated and far ranks | `run.py`, `loads` | `recorded.txt`; `ask-again` for repeated ones |
| Independent model, compiled output, times | `run.py` | `recorded.txt`, `times.txt`, `raw.csv` |
| Smallest negative control and a passing neighbour | `shared-answer`, `stale` | `not-always-shared`, `not-stale` and their neighbours; the refused files |

## Audit of the roots

`CA27G.Index`, `CA27G.Exact` and `CA27G.Controls`, each at `clients/CA27G/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA27G.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca27g/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA27G/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**One place for both bits of a key that no path drew.** A place for each prefix was rejected: 32 numbers far apart would have made up to 32 lines of places where one is enough. The price is that no place may hold a bit.

**The index is a value that `ask` returns.** Relying on GHC's laziness to fill a table was rejected: what is held couldn't be counted or proved, and the brief asks for both.

**The type of the index follows the marks** (`Held`), so a place exists exactly where a bit is open. An untyped tree with impossible cases was rejected.

**`later` keeps the parent's paths.** To make both sides at the first visit was rejected: half of the work would often be for nobody.

**The session holds the request.** With the keys as an argument of `ask`, an index could be read with another request.

## Left open

A theorem about the size of the index. Dropping places. An index that goes on when the fuel grows. The rank of a row by the same index.
