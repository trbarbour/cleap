# Step REP46 (December 2026): 226 tests for five shared fields

Brief `doc/TASK-LEAN-AFTER-726.md`, REP46. Report `doc/reports/REPORT-REP46.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `without`, `Follows`, `Passes`, `passes_iff` | brief: define the deletion and membership checks privately; Q22 | definitions without programs; the computed check is the condition |
| `Known.drop_iff`, `follows_sound` | brief: prove sufficiency using the known-field argument | theorems, from `one_known`, `known_of`, `Known.put` and `Known.take` of step REP38 |
| `Meets`, `enough` | brief: the theorem about clients, separate from the certificate | theorem, for any family of orders and bits in any nesting |
| `Patterns`, `family`, `family_meets` | one check for each number of fields left, not for each list of fields | theorem: the names and the nesting don't matter |
| `covers`, `covers_passes` | brief: compare kernel cost; a structural certificate | theorem; less than half of the time for five fields |
| `Passes.length`, `least` | brief: the counting lower bound for this criterion, by leaving out one field; empty tails and the single field | theorems, for any number of fields and any list of orders |
| `arrangements`, `seqs_length`, `total`, `family_length` | brief: recompute all cardinalities | theorems |
| `candidate`, `scripts/rep46/tails.py` (tests) | brief: the candidate is untrusted data | printed from the review; checked by the kernel, and by a program that shares no code with Lean |
| `candidate_passes`, `candidate_iff`, `candidate_least` (tests) | brief: separate certificate, theorem and restricted claim | kernel-checked; theorems |
| `without_one`, `written_twice`, `single` (tests) | brief: delete a tail, write one twice, mishandle the single field | theorem for every tail; kernel-checked |
| `single_needed`, `full_needed` (tests) | an adverse control with programs | theorems, with pieces of step REP29 |
| `decides_iff`, `swap_same`, `swap_differs` (tests) | an executable example | kernel-checked for five fields |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP46.txt` |
