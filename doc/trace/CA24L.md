# Step CA24L: a slice in the order of the request (26 December)

Source: `doc/TASK-AGDA-CA24.md`, CA24L. Report `doc/reports/REPORT-CA24L.md`. Base `01be3ec847ba15075c2f918e327ed5881e20bc81`. New files only, under `agda/clients/CA24L/`, `agda/test/refused/CA24L/` and `agda/ca24l/`, and the step's own `agda/caf3/inventory/CA24L.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Enumerate an offset slice in CA21F's request order | `Slice.rows-from`, `slice` | `run.py`: one comparison for each open key |
| Recover each fate by following that assignment through the tree | `own-place`, by CA20C's `fate` | `shown`; `run.py`: as many rows followed as asked for |
| Prove equality to the corresponding request-order specification | `slice-table` | Accepted for every request, offset and length |
| A permutation of the full path table at full demand | `permuted`, `full-permuted` | Accepted under coverage; `uncovered` without it |
| Use CA21G for cross-checks | `crossed` | Accepted; `run.py`, engine `c` |
| Opposing second draws | `opposed`, `never-literal` | `in-order`, `late-page` |
| Repeated keys, presets and cut | | `repeated`, `preset`, `stopped`, `three-ends` |
| Compare a small late page to building and sorting all rows | `sorted`; `run.py`, `measured` | `times.txt`, `raw.csv` |
| Smallest negative control and a passing neighbour | `by-position`, `sorted-page` | `not-by-position`, `not-sorted-page` and their neighbours; the refused files |

## Audit of the roots

`CA24L.Slice`, `CA24L.Exact` and `CA24L.Controls`, each at `clients/CA24L/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA24L.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca24l/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA24L/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The specification has the ends in it.** A theorem about the rows alone would hold for `by-position` as well, which gives rows the wrong ends.

**No coverage for the slice.** Coverage is needed only where the paths come in. So the theorem about slices also holds for a request that leaves a key out, and `uncovered` shows what the table then means.

**A lazy list from the offset, and `take`.** A second recursion that also counts the rows still wanted was rejected: it would need its own proof, and the counts show that only the wanted rows are followed.

**Sorting as a control only.** It is the obvious repair of the order, and it needs all paths before it can give the first row.

## Left open

A slice of the successes in this order. An index of the open keys in place of the list of decisions.
