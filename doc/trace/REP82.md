# Step REP82 (December 2026): two lists from what's left of them without each field

Brief REP82 of `doc/TASK-LEAN-AFTER-928.md` (#976). Report `doc/reports/REPORT-REP82.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Same₂`, `same₂_iff_perm` | brief: unordered pairs, with multiplicity | definition, and the same as a rearrangement of two-element lists |
| `Parts₂` | brief: abstract compatible pairs, no table and nothing of REP81 | definition |
| `vote`, `all_of_three` | brief: check agreement at anchor deletions separately | theorems; five other fields decide |
| `keep`, `eq_of_keep`, `clue` | note: a feature that tells the two lists apart | what a list says about two fields, by a search in a fixed order |
| `orient`, `glue₂` | brief: a constructive algorithm | definitions that compute; step REP71's `glue` does each side |
| `glue₂_fits`, `glue₂_nodup`, `pairs_iff` | brief: the seven-letter lemma | theorems, for seven fields or more |
| `pair_unique` | brief: uniqueness up to swapping | theorem, for five fields or more |
| `equal`, `order`, `support`, `mixed`, `collide`, `anchors` (tests) | brief: equal entries, an order feature with equal supports, a collision after one deletion, anchors | kernel-checked |
| `six_no_pair` (tests) | negative control: seven can't be made less | the note's six pairs, without going through all lists |
| `four_two` (tests) | negative control: five can't be made less | kernel-checked |
| `spoilt` (tests) | adverse control: one entry changed | kernel-checked |
| `scripts/rep82/pairs.py` | a second reading that shares no code with Lean | program with assertions |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#guard_msgs` on `#print axioms` in the tests, `scripts/classical-free/REP82.txt` |
