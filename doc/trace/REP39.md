# Step REP39 (December 2026): a last demand that tells true from false

Brief `doc/TASK-LEAN-AFTER-692.md`, REP39 (PR 726). Report `doc/reports/REPORT-REP39.md`. Base `7377f536`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Src.read` | brief: a final demand that distinguishes true and false | definition in REP31's syntax |
| `Src.read_draws`, `Src.read_fresh`, `Src.read_world` | brief: preserve sharing; freshness stays explicit | theorems: the same draws and labels |
| `Src.read_settled` | brief: settledness | theorem, for every program; no axiom |
| `Src.read_outcomes`, `Src.read_ways` | brief: the source multiset with multiplicity; D23 | theorems: the same list of results |
| `Src.count_read` | the purpose of the demand: REP31's count without the premise of a read result; D24 | theorem on `KicsLean.searchAt`; freshness and no cut are its premises |
| `ask`, `probe_read` | brief: exactly what changes in the search trace | theorem, for every term, map and fuel above 0 |
| `canon_choose`, `ok_choose`, `open_in`, `probe_choose` | the two new nodes finish at once | theorems, for linked and well-scoped maps |
| `Runs`, `tour_runs`, `runs_of_tour`, `bfs_nodes`, `searchAt_runs` | brief: required budget; D12 | the least budget of a round is its number of nodes, for any program |
| `halves`, `opens`, `runs_asked`, `Src.read_trace`, `Src.least_budget`, `Src.read_budget` | brief: number of occurrences and budget | theorems |
| `Src.read_same` | brief: an already settled constant | theorem: the whole result is equal |
| `Src.ways_halves` | design choice: split afterwards instead of searching further | theorem |
| `missed`, `shares_halves`, `Src.misread`, `wrong_reader` (test) | brief: an unread value classified as false | theorem and numbers |
| `Src.guess`, `Src.guess_ways`, `guessed`, `guess_reused` (tests) | brief: a final demand that adds a draw | theorem and numbers |
| `free_bit`, `two_aliases`, `fixed_bit`, `unused_draw`, `constant` (tests) | brief: the five cases | `Cleap/Tests/REP39Bits.lean` |
| `shared_bit`, `order`, `split_after`, `only_true` (tests) | sharing, the order of the answers, and a demand that loses `false` | the same file |
| `not_fresh`, `too_few`, `no_fuel` (tests) | the premises that are left, each broken | the same file |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP39.txt` |
