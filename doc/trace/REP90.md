# Step REP90 (December 2026): 1,994 tails for seven shared fields

Brief `doc/TASK-LEAN-AFTER-928.md`, REP90. Report `doc/reports/REPORT-REP90.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `scripts/rep90/plan.py` | brief: the budget and the stopping rule, fixed before the search | committed before the search ran; report, section 3 |
| `scripts/rep90/groups.rs` | brief: a different symmetry, a fresh start | the list; nothing relies on the program |
| `numbers`, `written`, `length`, `passes` (`Cleap/Tests/REP90Best.lean`) | brief: check a full candidate | kernel-checked |
| `scripts/rep90/check.py` | brief: check it independently | a second program, without Lean and without the search |
| `best_iff`, `best_count`, `better`, `decides_iff` (same module) | delivery: an importing client; the baseline of step REP79 | theorems, by step REP63's `client_iff` |
| `lost`, `doubled`, `boundary` (same) | brief: a lost unique demand, a doubled tail, a rejected boundary | theorems; kernel-checked |
| `swap_same`, `swap_differs` (same) | positive and adverse examples | kernel-checked |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP90.txt` |
