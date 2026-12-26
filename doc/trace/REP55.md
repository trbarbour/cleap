# Step REP55 (December 2026): the count of every program from its source, after a last demand

Brief `doc/TASK-LEAN-AFTER-754.md`, REP55 (PR 811). Report `doc/reports/REPORT-REP55.md`. Base `ebae4568`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Raw.read` | brief: combine REP39 and REP44 on an unlabelled closed bit source | definition: REP39's demand without labels |
| `Raw.read_settled` | brief: prove settledness | `rfl`, for every program |
| `Raw.read_outcomes`, `Raw.read_ways`, `Raw.read_world` | brief: which meaning is preserved when the original answer was unread; D23 | theorems: the results of the source, their number and order, and the world |
| `Raw.nodes_read`, `Raw.need_most` | brief: compute the bound for the transformed source; D12 | theorem: never smaller than that of the original |
| `Raw.inner`, `inner_run`, `inner_nodes`, `inner_settled`, `inner_outcomes`, `inner_world` | the reason why the old bound is enough | theorems, for every fuel, place and first label |
| `Raw.enough_read`, `Raw.opens_nodes` | brief: does the old node bound still suffice? | theorems: yes, with room for two nodes for each open answer |
| `Raw.count_read_from`, `Raw.count_read` | brief: the count for both values and an arbitrary first label; D24, Q22 | theorems |
| `Raw.count_halves` | the same count without changing the program | theorem from REP39's `Src.ways_halves` |
| `multiplicity`, `alias`, `mixed`, `read_before` (tests) | brief: raw answer multiplicity changes; an alias | `Cleap/Tests/REP55Open.lean` |
| `old_bound`, `old_run` (tests) | brief: the old node bound; an observed budget isn't enough | the same file |
| `no_fuel`, `too_few`, `wrong_world` (tests), `elsewhere` | brief: zero fuel, a wrong world | the same file |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP55.txt` |
