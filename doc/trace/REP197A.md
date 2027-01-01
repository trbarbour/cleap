# REP197A — steps REP191 to REP197 joined

"One coordinator-owned join after review", in `doc/TASK-LEAN-AFTER-1570.md` (PR 1635), note `doc/NOTE-LEAN-1570-FACES.md`. Report `doc/reports/REPORT-REP197A.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| **`known`** | the join: instantiate REP195's hypotheses only from checked certificates | theorem, with REP191 to REP194 |
| `open_`, `patterns`, `is_open`, **`remains`** | the join: recompute the survivors; combine REP196 and REP197 on matching premises | theorems, no premise is left |
| `exact` | the join: keep the lower bound at 6,400 until every remaining table is excluded | theorem, with step REP169 |
| `no_second` | REP197's conditional class exclusion, now without its premise | theorem |
| `countLeft`, `scripts/rep197a/left.py` | how much is left | evaluated in Lean, and counted without it |
| `some_left`, `star_needed`, `without_rule`, `free` | common rules: controls, and which pairs no rule covers | in the kernel; `free` evaluated |
| `Audit/examples/Cleap.Tests.REP197AJoin.entry` | E4, I10.3: every module has one category; nothing in the library uses the study | `lake exe inventory` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the test, `scripts/classical-free/REP197A.txt` |
