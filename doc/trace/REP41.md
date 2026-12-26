# Step REP41 (December 2026): completion counts for nested finite values

Brief `doc/TASK-LEAN-AFTER-692.md`, REP41 (PR 726). Report `doc/reports/REPORT-REP41.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Ty`, `Val`, `all`, `mem_all`, `all_nodup`, `Ty.depth` | brief: finite sums and products of bounded depth, and an explicit finite enumeration | definitions and theorems; `listings` (test) compares with a Lean inductive type |
| `Obs`, `Obs.count`, `count_obs` | brief: count the completions of a partial constructor observation by summing alternatives and multiplying active fields; agreement with the enumeration | theorem, for every type and depth |
| `Obs.meet`, `meet_fits`, `count_meet`, `meet_none_iff` | brief: a *consistent* observation | theorems |
| `countP_alt`, `countP_field`, `countP_apart` | brief: which part of the formula holds for every condition | theorems |
| `toTotal`, `all_flat`, `satisfying_flat`, `size_flat` | brief: develop the model from REP28 | theorems |
| `Pat`, `share`, `count_pat` | brief: an alias crossing fields | theorem, for any number of names at any depth |
| `count_pair`, `independent_iff`, `count_disjoint` | brief: state what prevents multiplication for shared fields | theorems |
| `count_family`, `count_erase` | an alias to a field that may not exist; what forgetting an alias costs | theorems |
| `Draw`, `Val.weight`, `count_weight`, `count_histories`, `drawn_eq` | brief: keep assignment counts separate from unconditional draw histories | theorems |
| `tree_size`, `tree_grows` | brief: bounded depth; common rules: the first obstruction | theorems |
| `nest`, `counts`, `counts_apart` (tests) | brief: a nullary alternative beside a nested optional pair, at depth two | `Cleap/Tests/REP41Nested.lean` |
| `inner_tag`, `inactive`, `deeper`, `together` (tests) | brief: an observation of the inner tag; an inactive child | the same file |
| `crossing_count`, `crossing_dependent`, `nested_count`, `optional_count` (tests) | brief: an alias crossing fields | the same file |
| `empty_accepts`, `no_product`, `overlap`, `no_environment`, `no_environment_free`, `either_no_product` (tests) | common rules: broken controls | the same file |
| `histories`, `histories_apart`, `no_factor` (tests) | brief: counts and histories apart | the same file |
| `flat_equal` (test) | the link to REP28's two equal bits | the same file |
| `Audit/examples/Cleap.Bridge.REP41*.entry`, `Audit/examples/Cleap.Tests.REP41Nested.entry` | E4, I10.3: every module has one category; nothing in the library uses the study | `lake exe inventory` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the tests, `scripts/classical-free/REP41.txt` |
