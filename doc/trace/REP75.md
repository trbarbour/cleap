# Step REP75 (December 2026): the gap for a tester that sees trees

Brief `doc/TASK-LEAN-AFTER-867.md`, REP75 (PR 928). Report `doc/reports/REPORT-REP75.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Field.val`, `reads_val`, `reads_find`, `reads_known` | the next two rows | theorems on REP38's model |
| `last_obs`, `last_same` | brief: lift the last-field obstruction into actual source semantics | theorems; `last_same` speaks of `SameOn` |
| `histories`, `worst_one` (tests) | brief: a field of one value with multiple choice histories | by evaluation |
| `worst_two` (test) | brief: a field of two values | by evaluation: the lemma fails there |
| `Tester.first_common` | a tester can't tell two environments apart too early | theorem |
| `fields`, `left`, `comps`, `comps_only` | brief: one common left transcript, the same environment for each lower-bound family | `left_right`, `same_look`; `comps_only` by evaluation |
| `need_first`, `need_second`, `all_empty`, `seventeen` | brief: more than sixteen | theorems |
| `constant`, `frugal`, `thrifty`, `bounds` | brief: an adaptive strategy; count complete probes; all inputs, no catalogue | theorems; the worst case stays 57 |
| `scripts/rep75/search.py` | where to look for the exact number | finite search, no proof |
| `sixteen_fail` and the examples (tests) | common rules: positive and adverse controls | `Cleap/Tests/REP75Gap.lean` |
| `Audit/examples/Cleap.Bridge.REP75Last.entry`, `Audit/examples/Cleap.Tests.REP75Gap.entry` | E4, I10.3: every module has one category; nothing in the library uses the study | `lake exe inventory` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the tests, `scripts/classical-free/REP75.txt` |
