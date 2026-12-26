# Step REP57 (December 2026): a normal form for constraints on bits

Brief `doc/TASK-LEAN-AFTER-754.md`, REP57 (PR 811). Report `doc/reports/REPORT-REP57.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Pos.idx`, `places` | brief: an explicit order | `idx_inj`, `mem_places`, `places_sorted` |
| `first`, `tidy`, `Least` | brief: each free class by its least active position | `first_spec`, `tidy_solved`, `tidy_least`; `tidy_fits`: no solution changes |
| `names`, `members`, `opens` | brief: free classes and open inputs, in order | `names_sorted`, `opens_sorted`, `members_head`, `count_names` |
| `normal`, `solved_unique`, `normal_some_iff` | brief: the same normal form exactly if the solutions agree | theorems |
| `normal_none_iff`, `normal_iff` | brief: contradiction treated separately | theorems |
| decidable equality of patterns, `sameSolutions` | common rules: an importing client | `sameSolutions_iff`; `client` (test) |
| `normal_mem` | brief: reordered equalities, duplicates | theorem |
| `Ren`, `Ren.con`, `Ren.pat`, `Ren.pull` | brief: renaming of positions | `Ren.sat_pull`, `Ren.fits_pat` |
| `normal_ren`, `none_ren` | brief: equivariance after renormalisation | theorems |
| `commutes_iff`, `commutes_all_iff` | brief: when literal commutation fails | theorems |
| `no_equivariant` | common rules: the first obstruction | theorem; `normal_is_one` (test) shows that its premises can hold |
| `chain_same`, `inactive`, `literals`, `reflexive`, `contradictions` (tests) | brief: the listed cases | `Cleap/Tests/REP57Forms.lean` |
| `mix_fails`, `mix_holds`, `later_name`, `twins_fail` (tests) | brief: permutations of positions, failure of literal commutation | the same file |
| `before`, `apart`, `same_count`, `loose_same`, `loose_unsolved` (tests) | common rules: adverse controls | the same file |
| `all_small` (test) | common rules: finite experiments apart from proofs | the same file, evaluated by the kernel |
| `Audit/examples/Cleap.Bridge.REP57*.entry`, `Audit/examples/Cleap.Tests.REP57Forms.entry` | E4, I10.3: every module has one category; nothing in the library uses the study | `lake exe inventory` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the tests, `scripts/classical-free/REP57.txt` |
