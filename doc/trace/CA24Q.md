# Step CA24Q: a page carried over to more fuel (26 December)

Source: `doc/TASK-AGDA-CA24.md`, CA24Q. Report `doc/reports/REPORT-CA24Q.md`. Base `1a3e0bd6cbe0023c9643edd2017d1b1e7b539e9e`, which has CA23E (PR 843), CA23H (PR 839) and CA22F (PR 838). New files only, under `agda/clients/CA24Q/`, `agda/test/refused/CA24Q/` and `agda/ca24q/`, and the step's own `agda/caf3/inventory/CA24Q.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Start after CA23E and CA23H, from their landed definitions | `CA23E.Carry`, `Moved`, `Block`, `Wins`, `CA23H.Page`, `Exact` | Both found at the base, with their reports and controls |
| Transport a page across refinement | `Refine.refined` | `moved-exact`; `run.py`, engine `m` |
| Prove when the old interval stays contiguous | `clean`, `keeps-interval` | `interval-kept`, `still-there`, `nothing-new`; `run.py`: no clean page is scattered |
| A scattered counterexample or a general contiguous theorem | Both | `scattered`; `bound-kept`, `whole-end-stays` |
| Retain identity by assignment | | `same-row`, `same-rows` |
| Compare batching by old end with per-row transport | `row-by-row`, `Program.singly` | `batched`; `recorded.txt`, `times.txt`, `raw.csv` |
| Changing success rank | `one-shift`, from CA23E's `gained` | `late-winners`; `run.py`, engine `s` |
| Unchanged finished rows | | `finished-unchanged`, `finished-cut` |
| Smallest negative control and a passing neighbour | `reread`, `count-on` | `not-reread`, `not-count-on` and their neighbours; the refused files |

## Audit of the roots

`CA24Q.Refine`, `CA24Q.Exact`, `CA24Q.Interval` and `CA24Q.Controls`, each at `clients/CA24Q/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA24Q.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca24q/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA24Q/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The offset and length as the page, not its rows.** A saved list of rows could be ranked again at the larger fuel, row by row. The pass needs only the two numbers, and `same-rows` ties its result to the saved page.

**A condition on the two bounds, not on the rows.** To compare all new positions would need the new fuel to be spent first. A bound is looked up down one path at the old fuel.

**Sufficient, with a control for the gap.** An exact condition would have to look below the halts, so it couldn't be known in advance. `lucky` shows a page that the condition refuses without need.

**A third way in the comparison.** The landed functions make a row more slowly than CA23H's `rows`. Without a pass for each row, that gain would have been counted as a gain of batching.

**The shift of a halted row isn't its rank.** For such a row `gained` counts only the winners of the ends before its own. The first version of the Python account expected the full change, and the comparison refused it.

## Left open

A page of the successes carried over. Halted rows that share their new path. A ranking that uses CA23H's sizes.
