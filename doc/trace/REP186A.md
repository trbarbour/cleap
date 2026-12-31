# REP186A — steps REP180 to REP186 joined

"A single later join", in `doc/TASK-LEAN-AFTER-1508.md` (PR 1570), note `doc/NOTE-LEAN-1508-MASKS.md`. Report `doc/reports/REPORT-REP186A.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `masks₁`, `masks₂`, `masks₄`, `marks₁`, `marks₂` | the join checks the exact premises: the copied definitions are the same | theorems |
| `two_values`, `one_pair` | the join: the steps cover four different masks or one equal pair, and `Broken` leaves nothing else | theorems |
| **`no_broken`** | the join: only established results of REP180 to REP184 go into REP175A | theorem, no premise is left |
| `three_common`, `patterns` | the join: REP183 on the branch of four absent lists | theorem |
| `Absent`, **`remains`**, `tails` | the join: list what survives, with REP185A and REP186 | theorems |
| `exact` | the join: no new lower bound until all three cases are excluded | theorem, with step REP169 |
| `countLeft`, `scripts/rep186/counts.py` | how much is left | evaluated in Lean, and counted without it |
| `both_occur`, `all_equal` | common rules: controls | theorems |
| `Audit/examples/Cleap.Tests.REP186AJoin.entry` | E4, I10.3: every module has one category; nothing in the library uses the study | `lake exe inventory` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the test, `scripts/classical-free/REP186A.txt` |
