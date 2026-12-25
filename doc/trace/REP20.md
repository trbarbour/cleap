# Step REP20 (December 2026): one of four observations from another source

Brief `doc/TASK-LEAN-AFTER-526.md`, REP20. Report `doc/reports/REPORT-REP20.md`. `T` is `Cleap/Tests/REP20Mix.lean`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `follows_self`, `SameIds`, `Follows.iff_sees`, `Follows.iff_ids`, `Queries.exchange_iff` | brief: state exactly what the common index enforces; D24, D33 | `three_of_second`, `first_refused`, `sharing_refused` (T) |
| `sameIds_iff_agree`, `Follows.both_agree` | brief: source identity apart from observation equality; the missing premise of an accepted mixture | `borrowed`, `allFour`, `refused_though_same` (T) |
| `Queries.any_same` | brief: may a mixture be used? | `mixture_lies`, the example after `index_isnt_source` (T) |
| `Follows.value_eq`, `common_values`, `Queries.projection_values` | brief: show where construction fails, for every index | `no_term` (T) |
| `Follows.table_iff`, `Follows.table_ends_iff` | brief: an inconsistent table at a wait and at completion | `half_first`, `half_second`, `half_whole`, `half_lies` (T) |
| `relabel`, `Follows.relabel_iff`, `Origins.relabel`, `relabel_agree`, `relabel_agree_of` | brief: a consistent relabelling | `relabelled_shows`, `merged_labels`, `one_table_lies` (T) |
| `pinned`, `onlyAt` (T) | brief: provenance of the generated declaration | `handMade`, `pinned_shares`, `one_level` (T) |
| No new observer, query or command | brief: no fifth observer or command | the queries are those of `Cleap/Tests/REP11Queries.lean` and `REP11Witnesses.lean` |
| Axioms: `propext`, `Quot.sound` at most | L13, D29 | `#print axioms` in the three modules, `scripts/classical-free/REP20.txt` |
