# Step REP138B (December 2026): three tails too many are three lists

Follow-up to `doc/TASK-LEAN-AFTER-1258.md` (PR 1314): no brief there joins steps REP137 to REP140. Report `doc/reports/REPORT-REP138B.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `triples` | the premise of step REP137 | theorem, from `spare_fit` of step REP140 |
| `four_iff`, `sorted` | the premise of step REP139 | theorems, from step REP137 |
| `assigned` | the premise of step REP138 | theorem, from step REP137 |
| `glued`, `surplus` | `Glues`, the premise of step REP140 | theorems |
| `seven_kind`, `next_bound` | step REP140's results without this premise | theorems |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the test, `scripts/classical-free/REP138B.txt` |
