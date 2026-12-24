# Step REP4 (December 2026): when may a store change its representation?

Brief `doc/TASK-REP4.md` (PRs 437, 452). Report `doc/reports/REPORT-REP4.md`. Started from main `e9da3fd6`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Store`, `Lawful`, `lists`, `tables` | brief, part 1 (stores A and B; empty, same-key and different-key laws) | `lists_lawful`, `tables_lawful` |
| `Agree`, `Closed`, `Lawful.closed`, `Lawful.agree_empty` | brief, part 1 (relation by lookup at every key, closed under updates, from any related states) | the theorems; no axioms |
| `toTable`, `toTable_unique`; `replay`, `keeps_of_operations`, `replay_unique` | brief, part 1 (the map is the only one that keeps the observations) | the theorems, for maps that keep the lookups and for maps that keep the updates |
| `Enumeration`, `expand`, `normal` | brief, part 1 (expansion, normal forms); assignment (where the enumeration enters) | `expand_agree`, `normal_agree`, `normal_idempotent`, `normal_iff`, `normal_fixes` |
| `hidden`, `no_raw_inverse`, `no_raw_inverse_pointwise` | brief, part 1 (no inverse on raw lists) | the theorems; test instance at `Key` and `Nat` |
| `Distinct`, `perm_of_agree`, `normal_order` | brief, part 1 and control "Order" (which theorem depends on the order); reused for `DecisionMap` | `orders_differ`, `orders_unseen`, `orders_length`; `SameEntries.perm` |
| `Client`, `run`, `Outcome.reads`, `SameRun`, `run_agree` | brief, part 2 (typed clients, no access to states, reads in order, legal continuations) | `run_agree`, by induction on the client |
| `agree_of_lookups`, `agree_iff`, `closed_iff` | brief, part 2 (converse, without defining the relation by clients); assignment (which laws enter) | the theorems |
| `bump`, `twice`, `adaptive` (tests) | brief, part 2 (reuse, coincident keys); assignment (adaptive read after two writes over a shadow) | `bump_same`, `twice_same`, `bump_value`, `twice_value`; `reads` and `final` examples |
| `client_direct`, `client_by_table`, `observer_of_normal` | brief, part 2 (the same statement by two routes) | the theorems |
| `tidy`, `deleteAll`, `normals` | brief, decision (does a normal form pay?) | `tidy_lawful`, `tidy_distinct`, `normals_lawful`; `scripts/rep4` |
| `history` (tests) | assignment (an observer of the raw history) | `find_head` and its example |
| `appending` (tests) | control "Wrong update" | `appending_wrong`, `appending_absent`, `appending_open`, `appending_closed` |
| `no_table_pop`, `deleteAll_table` | control "Pop" | the theorems and examples |
| `cases`, `passes` (tests) | control "Edge cases" | `#guard` for five stores, against answers written by hand |
| `fork`, `leaky` (tests) | `doc/REVIEW-AGDA-THROUGH-451.md` §4 (two branches from one state) | `fork_agree` and the example |
| `SameEntries` (tests) | `doc/REVIEW-CA8-CAF1.md` §6, `doc/REVIEW-AGDA-THROUGH-451.md` §4 (check the no-shadow invariant for each producer; `hasAlias`, `canon`) | `SameEntries.canon`, `SameEntries.addBinds`, `addBinds_nodup`; `shadowed`, `cycle` |
| `SameModels` (tests) | brief, decision (extra observations: aliases, joint models) | `SameModels.addBinds`, `directions`, `alone_lost`, `log_unseen` |
| `scripts/rep4` | brief, decision (conversion and update costs) | `REPORT-REP4` section 6 |
| No typeclass, no change of the runtime | brief, boundary | no library module in the diff |
| Axioms `propext`, `Quot.sound` at most | L13 | `#print axioms` in the tests, `scripts/classical-free/REP4.txt` |
