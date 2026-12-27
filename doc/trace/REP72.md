# Step REP72 (December 2026): the empty tail is never the one surplus tail for seven fields

Brief `doc/TASK-LEAN-AFTER-867.md`, REP72. Report `doc/reports/REPORT-REP72.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Bijective`, `Surplus` | brief: case B of the note, with counted projections | definitions; `bijective_iff` |
| `surplus_iff`, `surplus_empty_iff`, `tight_iff_empty` | brief: equivalence by removing or adjoining the empty word, including membership | theorems, for any letters |
| `Surplus.length`, `Bijective.covers` | such a table would have 1,958 tails and meet REP46's condition | theorems |
| `Fam`, `Fam.single`, `Fam.no_pair` | note: all singletons, no pairs; brief: no increasing-pair normalization | theorems |
| `Refuted.onto`, `Refuted.back`, `image_refuted` | use a refutation again under other names and backwards | theorems |
| `run`, `checkAll` | brief: a finite obstruction small enough for the kernel | definitions; the certificate is untrusted |
| `run_sound`, `tables_complete`, `all_refuted` | nothing is skipped, whatever the certificate is | theorems |
| `tables_exact` | what is returned is a table | theorem |
| `three`, `four`, `arrangements_five`, `five` (tests) | brief: 3, 42 and 9,348 labeled tables | kernel-checked; for five letters the names are counted by the script |
| `right₆`, `right₇`, `no_seven` (tests) | brief: seven letters | kernel-checked; theorem for seven letters or more |
| `no_empty_surplus` (tests) | note, case B | theorem |
| `example_real`, `example_covers`, `one_less`, `turned_not` (tests) | a positive case, and damage to it | kernel-checked |
| `needed`, `lost`, `not_two`, `early_served`, `no_free`, `tight_not` (tests) | adverse cases | kernel-checked, and a theorem for every certificate |
| `scripts/rep72/certificate.rs` | finds the certificates | untrusted |
| `scripts/rep72/tables.py` | a second count that shares no code | program with assertions |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP72.txt` |
