# Step REP97 (December 2026): a typed world below the root

Brief `doc/TASK-LEAN-AFTER-976.md`, REP97 (PR 1017). Report `doc/reports/REPORT-REP97.md`. Base `d4b040b4` (PR 1005), which has REP77 (PR 937).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `mv`, `mvM`, `mvL`, `mvW`; D23 | brief: change every program name in the same way | definitions for any map of names; guards and bindings included |
| `behind`, `behind_inj`, `behind_append` | brief: the same path suffix, injective | theorems |
| `not_onto`, `extend` | step REP13's theorems are for bijections, and a suffix isn't one | theorems: finitely many names are moved by a bijection |
| `size_mv`, `nodup_mv` | brief: preserve cardinalities | theorems, for every injective map |
| `lookup_mv`, `root_mv`, `typeAt_mv`, `root_stale` | brief: transport lookup | theorems |
| `canon_mv`, `check_mv`, `probe_mv`, `visit_mv`; D24 | the search with moved names | theorems, for every term |
| `go_mv`, `count_mv`, `count_at` | brief: transport count | theorems, every fuel and budget: numbers, flags, costs, and answers up to names |
| `worldAt`, `countedAt`, `countedAt_exact`, `stale_refused` | the checked client of REP77 at a place | theorems; `below_everywhere`, `stale_always` (tests) |
| `lift_probe` | brief: the first root-only operation | theorem; `guard_name` (test) |
| `beside_nodup`, `places_apart` | when unrelated unknowns collide | theorems |
| `nothing_moves`, `places` (tests) | brief: the empty suffix | `Cleap/Tests/REP97Client.lean` |
| `stale_root`, `stale_always` (tests) | brief: a stale root name | the same |
| `collision`, `no_collision`, `not_injective` (tests) | brief: a colliding unrelated path | the same |
| `generated` (test) | whether the generator's names move in the same way | a computation at one fuel, for one query |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP97.txt` |
