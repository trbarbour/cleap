# Step REP94 (December 2026): how many tight faces go together

Brief `doc/TASK-LEAN-AFTER-976.md`, REP94 (PR 1017). Report `doc/reports/REPORT-REP94.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Faces` | brief: a collection of six-field tight restrictions of one seven-field set; no surplus assumed | definition |
| `Faces.once`, `hint_sound`, `sifted` | brief: consistency on intersections | theorems; REP74's lists of faces are used again for sets of which less is known |
| `Faces.map`, `Faces.named`, `Faces.sorted`, `Faces.numbers` | brief: prove the renaming reduction | theorems |
| `Faces.covers`, `at_most_four`, `four` | brief: bound the number of missing letters, try to exclude five | theorems |
| `complete` | brief: state any completeness premise | a premise in the bridge module, proved in the tests from REP62's `found_six` |
| `marks`, `within`, `beyond`, `fresh` | the first form of `complete` needed over 14 GB in the kernel | `marked_iff`, `within_iff`, `beyond_iff`, `fresh_iff` |
| `Kind`, `kind_of_four`, `two_kinds` | the bound is reached, so what do four faces look like? | theorems; `kinds_ok` in the kernel |
| `reached`, `sizes`, `mirror` | brief: check a compatible pair | theorems: four faces that go together, for both kinds |
| `all_six`, `spoiled`, `swapped`, `one_kind` | adverse controls | theorems |
| `scripts/rep94/faces.py` | an independent count | exhaustive, without Lean's lists |
| `Audit/examples/Cleap.*.REP94*.entry` | E4, I10.3: every module has one category; nothing in the library uses the study | `lake exe inventory` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the tests, `scripts/classical-free/REP94.txt` |
