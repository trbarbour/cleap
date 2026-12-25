# Step REP25 (December 2026): does renaming hidden names commute with the solver's label?

Brief `doc/TASK-LEAN-AFTER-554.md`, "REP25" (PR 562). Report `doc/reports/REPORT-REP25.md`. Started from the round's base `699aec04`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `interned_ren`, `cols_ren`, `exactStore_ren`, `store_ren` | brief: relate exact stores by named columns before comparing labels | the theorems; `same_store`, `decided_store` |
| `read_ren`, `read_visible`, `upTo_replay` | brief: transport checked points | the theorems; `visible_value` |
| `leafLabel_ren`, `label_ren`, `enough_ren` | brief: preservation of dropping; equal budgets and radii, or only a later budget | the theorems: equal credit and radius suffice; `every_credit`, `first_point`, `three_labels` |
| `searchB_ren`, `searchB_seen` | brief: move a whole branch, context, log and decisions | the theorems, for whole rounds; `program_same` |
| `Moved`, `round_moved`, `labels_moved` | the same for a queue whose branches have different hidden names, as REP13 allows | the theorems; `own` |
| `valid_ren` | brief: a well-typed branch | the theorem |
| `upTo_found`, `upTo_opposed`, `AtomsUpTo`, `atoms_dropped`, `atoms_found` | brief: an explicit conditional theorem where the plain transport fails | the theorems; `other_order_settles` |
| `label_context`, `context_behind`, `untyped_unresolved` | brief: a control that fails to transport the context | the theorems; `left_behind`, `drop_lost`, `search_context` |
| `swapped`, `visible_value` (tests) | brief: a private-name swap, a visible name held fixed, a nonempty log | the theorems |
| `turned_upTo`, `other_order`, `search_order` (tests) | brief: inspect a change in column order; a reachable counterexample | the theorems |
| `merged`, `capture` (tests) | brief: REP13's bijection is needed | the theorems |
| No change of the solver, the search or a cache key | brief, last paragraph | no library module in the diff |
| Axioms `propext`, `Quot.sound` at most | L13 | `#print axioms` in the tests, `scripts/classical-free/REP25.txt` |
