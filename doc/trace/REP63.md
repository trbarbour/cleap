# Step REP63 (December 2026): tests for seven shared fields

Brief `doc/TASK-LEAN-AFTER-811.md`, REP63. Report `doc/reports/REPORT-REP63.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `line`, `join`, `Written`, `read` (tests) | the data is untrusted; brief: a compact verifier input | kernel-checked: each number of a list comes back from its tails |
| `withSeven`, `client_iff` (tests) | brief: a client theorem with smaller tables reused | theorems, by REP46's `enough` and `family_meets` and REP53's `quick_passes` |
| `count` (tests) | note: tails + 4,439 orders | theorem, by REP46's `family_length` |
| `explicit` (tests) | brief: check the empty tail and membership explicitly | theorem, for any list that passes |
| `REP63Note.passes`, `note_iff`, `note_count` | brief: the note's 2,422 words, 6,861 orders | kernel-checked, one lemma for each field; theorems |
| `REP63Best.passes`, `best_iff`, `best_count` | brief: an improvement under a declared budget | kernel-checked; theorems |
| `unserved`, `missing` (tests) | brief: a missing unique deletion | theorem, and one case checked by the kernel |
| `doubled`, `exchanged` (tests) | brief: a duplicate | theorems |
| `swap_same`, `swap_differs` (tests) | delivery: a client | kernel-checked: all orders for two pairs of programs |
| `scripts/rep63/tails.py` | brief: generate the greedy cover independently | program with assertions |
| `scripts/rep63/cover.rs` | the search for a shorter list | untrusted |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP63.txt` |
