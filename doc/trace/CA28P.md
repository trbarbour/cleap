# Step CA28P: count the union of three blocks (27 December)

Source: `doc/TASK-AGDA-CA28.md`, CA28P. Report `doc/reports/REPORT-CA28P.md`. Base `7d2ed620e4f2d8f172b2ced959d7d703ca1903de`, which has CA27F. New files only, under `agda/clients/CA28P/`, `agda/test/refused/CA28P/` and `agda/ca28p/`, and the step's own `agda/caf3/inventory/CA28P.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Count the distinct union of three aligned projections by pair and triple intersections | `Three.in-any`, `triple` | `any-right`, `union-of-three` |
| An identity without subtraction | | `sum-of-three` |
| Each overlap term justified constructively | `Lists.either-and-both`, `united` | `triple-exact`; `shared-with-third` and `triple-common` in `Exact` |
| Coincident images | | `coincident`; `run.py` |
| Pairwise nonempty, triple empty | | `pairwise`; `run.py` |
| A collision of hidden names | `joint` renames them apart | `hidden-collision` |
| Joint sizes measured before generalising | `extent` | `triple-extent`, `extents`; `recorded.txt`; report, section 6 |
| Smallest negative control and a passing neighbour | `without-triple`, `guessed` | `not-without-triple`, `not-guessed` and their neighbours |

## Audit of the roots

`CA28P.Three`, `CA28P.Lists`, `CA28P.Exact` and `CA28P.Controls`, each at `clients/CA28P/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA28P.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca28p/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA28P/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The triple is a joint block of a joint block,** not a new construction with three sides. So CA27F's theorem, used twice, says what it shows.

**A lemma about lists, not about blocks,** for the union of two blocks with the third. That union isn't the image of any single block in general, so CA27F's `sum` can't be used for it.

**Seven named numbers in a record,** not a list. A forgotten or doubled overlap is then seen in the type or in `balance`.

**All rows as the control inside Agda.** A table knows no classes and no solution, so it can't share a fault with the count.

## Left open

More than three blocks, starting from pairs that have nothing in common. Solving a pair once for itself and for the triple.
