# Step REP31 (December 2026): the link premise of REP28's count, derived for a small source language

Brief `doc/TASK-LEAN-AFTER-625.md`, REP31 (PR 654). Report `doc/reports/REPORT-REP31.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Src`, `Src.lift` | brief: a small source grammar of fresh finite draws, sharing, equality and tests, and its translation | definitions; an unbound variable and a draw without alternatives can't be written |
| `Src.draws`, `Src.world`, `Names` | brief: an explicit finite world | definitions; `worlds` (test) |
| `Within`, `canon_in`, `addBinds_linked`, `linkedTree_of_within` | brief: derive `LinkedTree`; D24 | theorems, for any term and any depth |
| `test_within`, `ensure_within`, `unify_within`, `Src.lift_linked` | brief: uniformly in fuel | theorems, for every fuel and program |
| `linkedTree_ref`, `translations`, `all_linked` | a link to queries that the generator made; no general generator claim | theorem; tests, for every fuel and supply |
| `testG_good`, `Src.lift_good` | brief: goodness, stated separately | theorems |
| `Src.Fresh`, `Src.world_nodup`, `look_append`, `Src.outcomes_eq` | brief: freshness, stated separately; Q22 | decidable on the source; theorems |
| `Settled`, `reads_of_settled`, `Src.settled`, `Src.lift_settled` | brief: the reader, stated separately | computed on the source; theorems |
| `budgetCut = false` in `Src.count_at` and `Src.count_ways` | brief: the budget, stated separately | a premise about the run |
| `Src.outcomes`, `Src.ways`, `Src.lift_sem`, `Src.ways_eq`, `Src.count_ways` | the count refers to the source and not to the translation; D23 | theorems on `KicsLean.searchAt` |
| `fixedS`, `fixed_count`, `fixed_apart`, `fixed_maps` (tests) | brief: instantiate the guarded count with aliasing and a fixed bit | the theorem, and the same numbers without a search |
| `reuse`, `no_world` (tests) | brief: break freshness | `Cleap/Tests/REP31Links.lean` |
| `omitted`, `omitted_unread` (tests), `linkedB_of_linked`, `not_linkedTree` | brief: omit an ID | the same file |
| `cut_short` (test) | brief: cut a run, by fuel and by budget; D12 | the same file |
| `open_answer`, `roots_needed` (tests) | an adverse control for the reader and for goodness | the same file |
| `unknown_number` (test) | brief: isolate the first unsupported constructor | the same file |
| The import of `Cleap.Bridge.REP31Source` in `Cleap/Bridge/E9Tests.lean` | J3 of `doc/TASK-E5.md`: every bridge module is seen by the registration check | `#registration_complete` |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP31.txt` |
