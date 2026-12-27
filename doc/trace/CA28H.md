# Step CA28H: what repeated scans and counts cost in selecting by number (27 December)

Source: `doc/TASK-AGDA-CA28.md`, CA28H. Report `doc/reports/REPORT-CA28H.md`. Base `6e98e1c3dd945540de99df884d82dddcf21c889b`. New files only, under `agda/clients/CA28H/`, `agda/test/refused/CA28H/` and `agda/ca28h/`, and the step's own `agda/caf3/inventory/CA28H.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Isolate CA25F's repeated membership and counting costs, without caching a prior request | `Factors.chosen`, with a `Way` for each cost | `recorded.txt`, `times.txt` |
| Original against premarked requested positions | `marks`, `picked` | `picked-is` |
| Original against CA23P-style initial counting | `left-by`, `paths-by` | `left-is`, `paths-are` |
| Equality, with misses, earlier decisions and skipped names | | `chosen-is`, `chosen-exact`; `missed`, `preset`, `skipped` |
| Hold the successful path list and demand fixed | `from-ends` takes the ends as an argument | `ends-same`; the same `kept-one` counts for all four |
| Matched and crossed orders | | `run.py`, loads |
| Scans, marks, allocation and startup separately | | `recorded.txt` for the first two; `times.txt` for the others, engines `e` and `i` for the search and the index |
| Smallest negative control and a passing neighbour | `by-draws`, `by-undecided` | `not-by-draws`, `not-by-undecided` and their neighbours |

## Audit of the roots

`CA28H.Factors`, `CA28H.Exact` and `CA28H.Controls`, each at `clients/CA28H/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA28H.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca28h/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA28H/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**A walk along each route, and not CA23P's marked search.** CA23P counts while it searches. Then the search itself would differ between the four, and its cost would be mixed with that of the counts.

**Marks as one bit for each position.** They could also hold the bit of a decided key or the place of its first request. The brief asks what the test for an open position costs, so only that is replaced.

**CA25F's own `kept` in all four.** It has a scan of its own, along the routes. Replacing it would be a third factor. The report names it as what remains.

**Equality with CA25F, not with the table.** It holds without coverage. The statement about the table then follows from CA25F's.

## Left open

The lookup of a key on the routes that are left. Short keys.
