# Step REP51 (December 2026): runtime paths and patterns of nested values

Brief `doc/TASK-LEAN-AFTER-726.md`, REP51 (PR 754). Report `doc/reports/REPORT-REP51.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `World`, `code`, `assign` | brief: link the runtime's paths to REP41's values | definitions; `code_inj`, `assign_inj` |
| `typeAt`, `Linked` (decidable) | brief: explicit well-scoping; REP37's link has one level of fields | definitions; `linked_nest` shows that REP37's link is a case of it, and `wellScoped_of_linked` what is left to assume |
| `leaves`, `size` | brief: the runtime share | definitions; `share_nest`: on REP37's types it is REP37's share |
| `read`, `pattern` | brief: REP41's patterns for paths | definitions; `pattern_total`: every well-scoped, linked path has one |
| `sat_iff` | brief: a path and its pattern say the same | theorem, for every nesting |
| `uses_all`, `region_eq`, `region_size` | brief: agreement of the runtime share and the pattern count | theorems |
| `path_inhabited` | brief: explicit inhabitation assumptions. The counts need none, a satisfying assignment does | theorem; `inhabited_needed` (test) |
| `share_pattern`, `region_nest`, `all_nest` | brief: the existing fragment first | theorems |
| `region_share_any` | what REP37's theorem needs | theorem |
| `Within`, `addAlias_type`, `linkedTree` | brief: one nested optional child; every path of a query fits the types | theorems, for any depth |
| `searchAt_nested`, `answer_pattern`, `ways_patterns` | brief: the runtime's answers counted by patterns | theorems |
| `guard_good` | the premise `Good` of the library, for guards of equalities | theorem |
| `rows`, `pattern_rows`, `assignments`, `apart` (tests) | common rules: a positive example, and an independent count | `Cleap/Tests/REP51Nested.lean` |
| `shared_path`, `inactive`, `contradictory`, `nothing_inside`, `nothing_beside` (tests) | brief: a shared name, an inactive child, a contradictory guard and an empty type | the same file |
| `merge_path` (test) | an equality of two unknowns whose constructors are known at two levels | the same file |
| `histories`, `no_factor` (tests) | brief: keep assignment and draw-history counts distinct | the same file |
| `old_share`, `before_fails` (tests) | brief: the existing fragment, and its limit | the same file |
| `generated` (test) | a query that `@[logic]` writes has these paths | the same file, by evaluation |
| `absent_child`, `wrong_type`, `wrong_fields`, `cycle`, `twice` (tests) | common rules: adversarial controls | the same file |
| `Audit/examples/Cleap.Bridge.REP51*.entry`, `Audit/examples/Cleap.Tests.REP51Nested.entry` | E4, I10.3: every module has one category; nothing in the library uses the study | `lake exe inventory` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the tests, `scripts/classical-free/REP51.txt` |
