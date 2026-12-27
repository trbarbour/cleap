# Step REP81 (December 2026): compatible pairs from two surplus tails

Brief `doc/TASK-LEAN-AFTER-928.md`, REP81. Report `doc/reports/REPORT-REP81.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `takeAll`, `spare` (`Cleap/Bridge/REP81Pairs.lean`) | brief: cancel one copy of each required word; an executable extraction | definitions |
| `takeAll_perm`, `spare_perm`, `spare_length`, `two` (same) | brief: the two leftover words | theorems, by REP53's `onto` and REP71's `take_out` |
| `count_spare` (same) | brief: a count equation | theorem, by REP71's `targets_count` |
| `targets_swap`, `compatible` (same) | brief: compatibility for two deletions, no hypothesis that the words differ | theorems, for any number of surplus tails |
| `spare_added` (same) | brief: a tight table plus copies | theorem |
| `seven` (tests) | delivery: an importing client | theorem |
| `copies`, `copies_all`, `one_without`, `odd_tail`, `one_absent` (tests) | brief: two copies; different words that coincide after a deletion | kernel-checked; theorem |
| `short`, `short_fits` (tests) | brief: a family short of one demand | kernel-checked |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP81.txt` |
