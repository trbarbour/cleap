# Step REP50 (December 2026): bounds on a count when the node budget runs out

Brief `doc/TASK-LEAN-AFTER-726.md`, REP50 (PR 753). Report `doc/reports/REPORT-REP50.md`. Base `cf83846a`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Between`, `between`, `mass`, `waiting` | brief: credit only completed occurrences, bound the rest by the unexplored disjoint regions; D24 | definitions on REP24's `round`, one traversal |
| REP24's `round`, `searchAt_round` (existing) | brief: a private traversal with a proved projection to the existing reply | reused; the projection covers the answers and both flags |
| `valued_between`, `Src.ways_between`, `Raw.ways_between` | brief: lower and upper bounds on each source count at one positive fuel; D23, Q22 | theorems, for every budget |
| `next`, `round_succ` | one more node of budget is one more step | theorem for every program |
| `share_swap`, `mass_kids`, `step_within`, `nested`, `Src.between_nested` | brief: tightening as the budget increases | theorems |
| `split_same`, `late` (test) | brief: the first obstruction to strict tightening | theorem; 7 of 15 nodes move nothing |
| `closed_iff`, `Src.between_closed` | the bounds meet exactly if the budget sufficed | theorems |
| `Src.between_exact` | brief: exact counts when the sufficient bound is met | theorem with REP36's `nodes` |
| `replied`, `mass_size`, `between_reply`, `Src.between_replied` | brief: what the public reply forgets | theorems: right bounds from the reply, never better |
| `forgotten`, `same_reply` (tests) | the same | theorem about every rule that reads only the world and the reply |
| `children`, `alias`, `refused`, `mixed` (tests) | brief: zero budget, a cut between two children, aliasing, a refused guard, a fully explored tree | `Cleap/Tests/REP50Cuts.lean` |
| `both_ends` (test) | the bounds can't be better from the same account | the same file |
| `no_fuel`, `unread`, `one_label`, `not_added` (tests) | each premise matters; brief: do not sum repeated rounds | the same file |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP50.txt` |
