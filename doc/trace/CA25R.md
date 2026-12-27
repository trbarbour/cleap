# Step CA25R: does more fuel keep a page's assignments? (26 December)

Source: `doc/TASK-AGDA-CA25.md`, CA25R, with the review's note on empty pages and distinct positions. Report `doc/reports/REPORT-CA25R.md`. Base `07f5295bf9a388aab893ed05b3d0177a52931ee6`, which has CA24Q. New files only, under `agda/clients/CA25R/`, `agda/test/refused/CA25R/` and `agda/ca25r/`, and the step's own `agda/caf3/inventory/CA25R.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Decide exact interval preservation from transported positions | `Decide.leaves`, `leaver` | `run.py`, engines `d`, `o`, `e` |
| Necessity and sufficiency | `Window.all-taken`, `filled` | `leaves-kept`, `kept-leaves`; for assignments `still-shown`, `none-new`, `shown-leaves` |
| Clipped pages | `Window.members` | `clipped`; the same theorems, for every length |
| Separately from order | `Decide.in-order` | `order-kept`, `kept-order`, `neither-moves`, `unmoved-both`; the refused files |
| Empty, singleton, clean, lucky, scattered | | `empty`, `single`, `clean-page`, `lucky`, `scattered`, `scattered-mixed` |
| Carry CA23H's powers into ranking below a halt | `Rank.row-number`, `rank`, `goes` | `row-number-exact`, `rank-exact`, `gone-exact` |
| Count bit work as well as tree visits | `run.py`, `counted` | `recorded.txt` |
| Smallest negative control and a passing neighbour | `ends-stay`, `one-piece` | `not-ends`, `not-one-piece` and their neighbours |

## Audit of the roots

`CA25R.Rank`, `CA25R.Decide`, `CA25R.Window`, `CA25R.Exact` and `CA25R.Controls`, each at `clients/CA25R/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA25R.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca25r/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA25R/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**A test of all rows, not of the least and largest position.** The extremes need a case for empty pages, and gain nothing: each row is looked at once either way.

**The answer names a row.** A Boolean would say less, and the row is at hand when the test fails.

**The same page, not any page.** Rows in one piece elsewhere are a different claim, and `one-piece` shows that the two differ.

**The facts about numbers in a module of their own.** `Window` knows only a function that keeps numbers below a bound and never sends two to the same one. So the tree plays no part in the counting argument.

**A new pass proved equal to CA24Q's,** and not a change to CA24Q or CA21G. All theorems of CA24Q carry over by one equation.

**Two entries, `leaves` and `judge`.** With clean bounds the first needs no rows. The order needs them always, and one pass then serves both answers.

## Left open

Passing over ends that lie wholly on the page. An index for the decisions along a row. The powers in the bounds test.
