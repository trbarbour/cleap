# Step REP44 (December 2026): the count from the source alone

Brief `doc/TASK-LEAN-AFTER-692.md`, REP44 (PR 726). Report `doc/reports/REPORT-REP44.md`. Base `cf83846a`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Raw.nodes`, `Raw.need`, `Raw.alternatives` | brief: an explicit computed budget, for a source without labels | definitions on the text |
| `Raw.nodes_alloc` | brief: instantiate the node theorem on the freshly labelled source | theorem: REP36's bound, whatever the first label |
| `Raw.runFrom`, `Raw.worldFrom`, `Raw.runFrom_eq` | brief: check every supply and world conversion; Q22 | definitions; theorem for every fuel, place, first label and supply |
| `Raw.world_sizes`, `Raw.outcomes_length`, `Raw.size_world` | the world is that of the source | theorems |
| `Raw.enough_from`, `Raw.enough`, `Raw.visited` | the budget suffices, without a premise about the run; D12 | theorems on `KicsLean.searchAt` |
| `Raw.count_source` | brief: the unlabelled count with positive fuel, settledness and the budget; D23, D24 | theorem |
| `Raw.count_here` | brief: a corollary at the computed budget | theorem |
| `Raw.count_from`, `Raw.count_same` | the count doesn't depend on names, fuel or budget | theorems |
| `counts`, `tight`, `wasteful` (tests) | brief: tight and wasteful examples | `Cleap/Tests/REP44Count.lean` |
| `too_small`, `not_read`, `no_fuel` (tests) | brief: cut and unread examples; each condition matters | the same file |
| `below_bound` (test) | brief: sufficient need not mean least | the same file; report, section 4 |
| `elsewhere`, `names`, `wrong_world` (tests) | brief: supply and world conversions, with a broken control | the same file |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP44.txt` |
