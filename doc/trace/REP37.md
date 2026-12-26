# Step REP37 (December 2026): assignments of a finite type whose second constructor has two bits

Brief `doc/TASK-LEAN-AFTER-654.md`, REP37 (PR 692). Report `doc/reports/REPORT-REP37.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Two`, `Kind.values`, `Inputs`, `Inputs.all` | brief: source assignments of a sum of one constructor without arguments and one with two bits | definitions; `Inputs.mem_all`, `Inputs.all_nodup`; `five` (test) |
| `restrict`, `pad`, `restrict_fibres`, `restrict_val` | brief: the restriction to active fields; inactive bits contribute no multiplicity | theorems |
| `World`, `vals`, `all`, `val`, `val_coherent` | brief: conditional worlds; D24 | definitions; an assignment holds whole values, so a bit that isn't there can't be listed |
| `total_draw`, `total_flip` | what the decomposition rests on | theorems |
| `Linked`, `factor`, `share`, `region_share`, `share_split` | brief: a constructive decomposition | theorems, for any world whose constructors have bits |
| `At`, `canon_at`, `addAlias_linked`, `Within`, `linkedTree_of_within` | brief: the path-count theorem, for the runtime's own maps; equal constructors make their bits equal | theorems, at every fuel |
| `searchAt_family`, `searchAt_count` | brief: the path-count theorem | theorems on `KicsLean.searchAt` |
| `Src`, `Src.eval`, `Src.ways`, `Src.lift`, `lift_sem`, `ways_eq`, `count_ways` | brief: a small explicit translation; D23, Q22 | theorems; a bit can be named only in the branch that has it |
| `lift_linked`, `lift_good`, `Src.settled`, `lift_settledIn` | the premises of the count, each on its own | theorems; `settled` is computed on the source |
| `not_linked_before`, `before_fails`, `loose_counts` (tests) | brief: exactly why the existing link cannot express it | theorem; `Cleap/Tests/REP37Worlds.lean` |
| `linked_widen`, `share_widen` | the earlier link is a special case | theorems |
| `onlyNoneS` (test) | brief: a guard selecting the nullary branch leaves one | the same file: `rows`, `assignments`, `apart` |
| `aliasedS`, `aliasReadS`, `laterS`, `crossS`, `aliased_maps`, `later_map` (tests) | brief: aliasing of the two bits | the same file |
| `isNoneS`, `firstS` (tests) | brief: a partially demanded constructor | the same file |
| `four_numbers`, `no_factor` (tests) | brief: distinguish value counts from draw histories and search occurrences | the same file |
| `wrong_arity`, `unscoped`, `open_answer`, `cut_short` (tests) | common rules: negative controls | the same file |
| `no_deeper`, `nested_fails` (tests) | common rules: the first failure boundary; brief: no recursion | the same file |
| `translations`, `generated_linked`, `nested_fuel`, the refusal of `=:=` (tests) | a link to queries that the generator made; no general generator claim | the same file |
| `Audit/examples/Cleap.Bridge.REP37*.entry`, `Audit/examples/Cleap.Tests.REP37Worlds.entry` | E4, I10.3: every module has one category; nothing in the library uses the study | `lake exe inventory` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the tests, `scripts/classical-free/REP37.txt` |
