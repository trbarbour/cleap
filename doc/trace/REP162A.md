# REP162A — seven fields need 6,400 orders

Last item of the evidence chain in `doc/TASK-LEAN-AFTER-1379.md` (PR 1440). Report `doc/reports/REPORT-REP162A.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `same_words`, `same_codes` | the exclusions of steps REP160 and REP161 speak of the arrangements of steps REP158 and REP159 | finite checks, all 107 arrangements |
| `short`, `long` | the two premises of step REP162 | theorems of steps REP160 and REP161 |
| `next_bound`, `bounds` | 6,400 orders with no premise that a table is excluded; 6,427 are enough | theorems, with step REP142 |
| `no_kind`, `not_enough`, `tails_bound` | no table for seven fields has three extra lists, so at least 1,961 tails | theorems, with steps REP138B and REP162 |
| `other_words`, `wrong_side` | the comparison sees the digits; the two exclusions are different | `decide` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the test, `scripts/classical-free/REP162A.txt` |
