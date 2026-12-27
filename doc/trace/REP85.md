# Step REP85 (December 2026): labels in the generator's order

Brief `doc/TASK-LEAN-AFTER-928.md`, REP85 (PR 976). Report `doc/reports/REPORT-REP85.md`. Base `aa683e36` (PR 920), which has REP13, REP35 and REP67.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Raw.late`, `Raw.lateTrans`, `lateTrans_eq` | brief: a private translation that numbers operands before the operator and `false` before `true` | definitions, and the theorem that the pass is the lifting of the labelled program |
| `Perm`, `Perm.both`, `Perm.swap`, `Raw.move`, `late_move` | brief: an explicit label bijection to the old order | both inverse laws are fields of `Perm`; theorem for every program |
| `renL`, `test_ren`, `ensure_ren`, `unify_ren`, `relabel_lift`; D23 | other labels are only other names in the term | theorems, at every fuel |
| `probe_ren`, `visit_ren`, `bfs_ren`, `searchAt_ren`, `late_search`; D24, D42 | brief: no choice moves | theorems, at every fuel, place and budget |
| `late_world`, `late_shares` | brief: transport of the world and occurrence shares | theorems, also for a cut search and an unread result |
| `Late`, `Late.count` | the count of a generated query | theorem, at every place, positive fuel and budget from the source's bound on |
| `bothDraw`, `nestedEq`, `aliased`, `below` (queries) | brief: both branches drawing, a nested equality, an alias and an unused draw | `both_count`, `nested_count`, `aliased_count`, `below_count`, `runs` (tests) |
| `traces_differ`, `not_old`; `late_visible` | brief: a counterexample to literal trace equality if labels are observed | tests; the theorem for what stays equal |
| `old_world`, `uneven`, `each_exchange`, `cut_run` (tests) | common delivery: adverse controls | `Cleap/Tests/REP85Client.lean` |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP85.txt` |
