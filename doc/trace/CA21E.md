# Step CA21E: won, lost and halted assignments, counted without a table (26 December)

Source: `doc/TASK-AGDA-CA21.md`, CA21E. Report `doc/reports/REPORT-CA21E.md`. Base `c48309a1e6ad5744a1ea54d5d133a3edde6903cf`. New files only, under `agda/clients/CA21E/`, `agda/test/refused/CA21E/` and `agda/ca21e/`, and the step's own `agda/caf3/inventory/CA21E.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from another CA21 study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Use CA20C's `Ends` and `Partition` | `Fates.count` on `ends`; `Covers` | Imports of `Fates` and `Exact` |
| Weights from the route and the incoming decisions | `Fates.weight`, `tally` | `run.py`: four wrong weights are noticed |
| Each number is the length of the filtered table | `Exact.won-count`, `lost-count`, `halted-count`, with `with-fate` | Accepted for all trees and fuels; `mixed-listed`; `HaltedAsLost` |
| The sum is the number of consistent assignments | `Exact.whole-count`, `whole-power` | Accepted; `uncovered` shows that coverage is needed |
| Zero halted weight and the status | `Exact.zero-exhausted`, `exhausted-zero` | Accepted without coverage; `mixed-status` |
| Repeated requested keys | `Covers` allows them | `repeated`; `run.py`, two of six words |
| Unused bits, aliases | The weight counts keys, and each key once | `unused`, `repeated`: one plan draws a key twice |
| Presets | `follow δ` | `preset`; `run.py`, three of four lists |
| A rejected guard | An end `lost` | `mixed-fates` |
| A constant result | Weights are by end, not by value | `constant`, `not-answers`, `EndsForRows` |
| A wide request with few ends | `Controls.wide`, `run.py`'s `wide` | `wide-fates`; 64 and 256 keys compiled |
| No materialised table in the compiled count | `Fates` imports only `follow` from CA19B's `Table` | `run.py`: the solver is entered 0 times, and by the control more than 2^width times |

## Audit of the roots

`CA21E.Fates`, `CA21E.Exact` and `CA21E.Controls`, each at `clients/CA21E/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA21E.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca21e/Main.agda` is the driver, with the study's only postulate, input and output. The files under `test/refused/CA21E/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The fate of a row is `own-kind`, which follows one assignment.** Filtering by the end in whose block a row stands would make the theorem say little more than its definition.

**One pass, one record.** Three separate counts would walk the ends three times. A record's fields can be computed again when used separately, so `run.py` counts the entries of `weight`: one for each end.

**A multiplication for each open key.** CA19B's `power k` adds `power` to itself, so it takes 2^k steps when run. `two^-power` proves the two equal.

**The control lists rows.** It uses the same reader, tree and ends, so that only the way of counting differs.

## Left open

A count that doesn't enumerate the paths. Times.
