# REP175A — steps REP169 to REP175 joined

"One coordinator-owned join after review only", in `doc/TASK-LEAN-AFTER-1440.md` (PR 1508), note `doc/NOTE-LEAN-1440-FOUR.md`. Report `doc/reports/REPORT-REP175A.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `anchors`, `split`, `fromRows` and two examples | the join: match the precise hypotheses of REP169 to REP174 | theorems; the copied definitions are the same |
| `vary_all`, `alike_of` | the join: REP171 and REP172 together leave no third case | theorems |
| `two_presences`, `Broken` | the join: REP171 with REP174, and the obstruction in full | theorem, definition |
| `lone_out` | the join: REP172's last case against REP173 | theorem |
| `words` | the join: four global words, or the obstruction | theorem |
| `few_full`, `two_short`, `patterns`, `lengths` | the join: REP175 on the glued branch only, with REP173 | theorems |
| `Remains`, `remains`, `tails` | the join: list surviving obstructions explicitly | theorems |
| `exact` | the join: keep 6,400 until every case is excluded | theorem, with step REP169 |
| `quads_left`; `countLeft` | the join: how much is left | in the kernel; evaluated |
| `views_apart`, `three_full` | common rules: controls | theorem; in the kernel |
| `Audit/examples/Cleap.Tests.REP175AJoin.entry` | E4, I10.3: every module has one category; nothing in the library uses the study | `lake exe inventory` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the test, `scripts/classical-free/REP175A.txt` |
