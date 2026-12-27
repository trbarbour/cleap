# Step CA29E: three blocks with the empty joint blocks skipped (27 December)

Source: `doc/TASK-AGDA-CA29.md` (PR 1148), CA29E. Report `doc/reports/REPORT-CA29E.md`. Base `b19ded70933e805712f383c5b68402905aaaf960`, which has CA28P. New files only, under `agda/clients/CA29E/`, `agda/test/refused/CA29E/` and `agda/ca29e/`, and the step's own `agda/caf3/inventory/CA29E.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Skip pairs touching a known empty image | `Short.pair` | `pair-is`; `empty-blocks` |
| Omit the triple after any empty pair | `Short.common` | `common-is`; `one-pair-empty` |
| Agreement with `in-any` | | `short-is`, `in-any-is` |
| Retain the triple on CA28P's pairwise example | `common` solves it if no pair is empty | `pairwise`: 7 solved |
| A plan with all intersections empty and one with all equal images | | `all-apart`, `equal-images`; `recorded.txt`, `times.txt` |
| Actual solves, formula sizes and overhead against the original seven | `solves`; engines `u` and `v` | `run.py` counts entries of `tuples` and requires the expected number |
| Smallest negative control and a passing neighbour | `skipped-too-much` | `not-skipped-too-much`, `skipped-neighbour`, `SkippedPair` |

## Audit of the roots

`CA29E.Short`, `CA29E.Exact` and `CA29E.Controls`, each at `clients/CA29E/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA29E.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca29e/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The file under `test/refused/CA29E/` is a test that must fail, and no root imports it.

## Decisions, and what was rejected

**All seven numbers are proved equal, not only the union.** Then every later use of CA28P's numbers holds here, too.

**Numbers are passed as arguments,** not read from a record that is still being made. So a number that is tested and printed is solved once, which `run.py` checks.

**No early stop after the first empty pair.** The other pairs still count in the union.

## Left open

Reusing the solution of a pair for the triple. More than three blocks, where one empty pair saves every larger choice that contains it.
