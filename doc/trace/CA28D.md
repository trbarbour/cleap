# Step CA28D: new results and kept paths in one pass (27 December)

Source: `doc/TASK-AGDA-CA28.md`, CA28D. Report `doc/reports/REPORT-CA28D.md`. Base `6e98e1c3dd945540de99df884d82dddcf21c889b`. New files only, under `agda/clients/CA28D/`, `agda/test/refused/CA28D/` and `agda/ca28d/`, and the step's own `agda/caf3/inventory/CA28D.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Fuse CA26G's `further` and `updates` | `Fused.events`, `all-onward`, `news` | `new-is`, `kept-is`, `new-rows-are` |
| Both projections equal their landed counterparts across a sequence of fuel increases | `sequence` | `sequence-is`, `sequence-rows`, `sequence-fresh`, `tables` |
| Preserve route-only changes separately | `route-only`, `rerouted` | `route-only-is`, `long-halt` |
| Count invocations of the continuation, for either or both projections | `onward`; `on-for-ends` and `on-for-stops` for CA26G | `recorded.txt`; `same-ends`, `same-kept` |
| Unchanged fuel | | `unchanged`, `late-steps`; `run.py`, "no new unit" |
| A longer halt | | `long-halt`; `run.py`, "longer halt" |
| A wide request, compact new ends without rows | `News.new` | `one-entry`; `run.py`, "wide", with no call for numbers |
| Smallest negative control and a passing neighbour | `keeps-old`, `one-after-other` | `not-keeps-old`, `not-one-after-other` and their neighbours |

## Audit of the roots

`CA28D.Fused`, `CA28D.Exact` and `CA28D.Controls`, each at `clients/CA28D/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA28D.Program` is executable support, though it needs no weaker option: it reads and prints text. Its two equations only say that the counted form of CA26G's passes is CA26G's. `ca28d/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA28D/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**One list of events, and not a pair of lists built side by side.** A pair would have to be joined at each draw, for both lists. In compiled Agda a function that returns a record can also run once for each field. The list keeps the order of all paths, which the pair loses (`not-one-after-other`).

**A finished event has a value or none, and not a `Kind`.** So a halted path can't be among the finished ones, by its type.

**Longer routes from the kept paths.** A path that stopped again has its route, so a third pass isn't needed.

**One record for the readings.** The new ends, the kept paths and all paths in order are three readings with the same two laws, so the step from one path to all is proved once.

**CA26G's `at-rows` for the numbers,** so that equality of rows follows from that of ends.

## Left open

Routes that aren't put together anew at each increase. Rows sorted by their numbers.
