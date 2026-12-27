# Step REP83 (December 2026): a table for six fields whose surplus comes from no two tails

Brief `doc/TASK-LEAN-AFTER-928.md`, REP83 (PR 976). Report `doc/reports/REPORT-REP83.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `pairs`, `overlap` | brief: check the note's example, prove overlap | in the kernel, 15 overlaps |
| `Fits`, `none_fits`, `two_fit`, `no_two` | brief: exclude even a single global candidate | theorems, over all lists |
| `times`, `Table` | brief: exact multiplicities and the empty demand | definitions; `no_empty`, `one_twice`, `one_less` |
| `tally`, `tally_iff`, `table`, `table_iff` | a check that the kernel can run on 328 tails | theorems: the check says exactly `Table` |
| `numbers`, `big`, `six`, `big_length` | brief: can the pairs be the two extras of a table of size 328 | in the kernel |
| `Table.passes`, `big_passes`, `clients` | the table is a covering table in the sense of REP46, also for clients | theorems |
| `Table.dup_fits`, `Table.spare_fits`, `Table.all_needed`, `every_needed`, `big_needed`, `least_or_not` | brief: do not infer one fact from the other; what the answer means for smaller tables | theorems |
| `control`, `control_spare`, `other_pair` | positive example, adverse controls | in the kernel |
| `scripts/rep83/check.py` | an independent check from the definitions | finite check |
| `Audit/examples/Cleap.*.REP83*.entry` | E4, I10.3: every module has one category; nothing in the library uses the study | `lake exe inventory` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the tests, `scripts/classical-free/REP83.txt` |
