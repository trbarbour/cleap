# Step REP65 (December 2026): a normal form that follows every renaming

Brief `doc/TASK-LEAN-AFTER-811.md`, REP65 (PR 867). Report `doc/reports/REPORT-REP65.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Slot`, `Cell`, `Form` | brief: the class itself in place of a chosen place, with decidable membership | definitions; an inactive field has no slot, by the type |
| `ofPat`, `form` | brief: avoid choosing an arbitrary member | `ofPat_tidy`: the names of the pattern don't show |
| `shape`, `forced`, `joined`, `Agree` | brief: equality at a specified observation | `eq_of_agree` |
| `Form.same` | common rules: an importing client; brief: executable | `same_iff`; `client` (test) |
| `toPat`, `ofPat` | brief: executable maps to and from the ordered form | `toPat_ofPat`, `ofPat_toPat`, `form_normal`, `normal_form` |
| `Holds`, `Valid`, `valid_unique` | brief: uniqueness under that equality | theorems; `oneway_invalid` (test) shows that validity is needed |
| `form_iff`, `form_none_iff` | what makes it a normal form; brief: contradiction | theorems |
| `ident`, `comp`, `inv`, `rename` | brief: renaming | `pos_comp`, `inv_pos`, `pos_inv`; `at_rename` |
| `rename_ident`, `rename_comp`, `rename_inv`, `inv_rename` | brief: renaming and inverse laws | theorems |
| `form_ren` | brief: a normal form that commutes with renaming | theorem; `mix_form'`, `all_small` (tests) by evaluation |
| `holds_rename`, `rename_valid` | brief: the same | theorems |
| `toPat_rename`, `toPat_commutes_iff` | brief: where an ordered encoding still needs renormalisation | theorems; `mix_pattern`, `listed_fails` (tests) |
| `swap`, `contradictions`, `forced_view`, `open_none` (tests) | brief: the two-bit swap, contradiction, a forced literal, inactive fields | `Cleap/Tests/REP65Forms.lean` |
| `apart`, `wrong_way`, `oneway_same` (tests) | common rules: adverse controls | the same file |
| `Audit/examples/Cleap.Bridge.REP65*.entry`, `Audit/examples/Cleap.Tests.REP65Forms.entry` | E4, I10.3: every module has one category; nothing in the library uses the study | `lake exe inventory` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the tests, `scripts/classical-free/REP65.txt` |
