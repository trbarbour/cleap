# Step REP79 (December 2026): a shorter list for seven shared fields

Brief `doc/TASK-LEAN-AFTER-867.md`, REP79. Report `doc/reports/REPORT-REP79.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `exchanged`, `Served`, `Served.quick` (`Cleap/Bridge/REP79Local.lean`) | brief: a frozen neighbourhood that keeps all exterior coverage obligations | theorem, for any number of fields from two on |
| `served_of_quick` (same) | the local condition asks for nothing that isn't needed | theorem |
| `exchange`, `exchange_quick` (same) | brief: a verified exact exchange; refuse a repeated letter | theorems, by REP53's `quick` |
| `local_exchange`, `passes` (tests) | brief: verify the improvement | kernel-checked: the 21 demands of three tails; theorem from REP63's list |
| `best_iff`, `best_count` (tests) | brief: with the landed client theorem | theorems, by REP63's `client_iff` and `count` |
| `corrupted`, `quick_false` (tests) | brief: reject a corrupted boundary | kernel-checked; theorem that the list itself fails |
| `repeated` (tests) | brief: reject an invalid repeated letter | kernel-checked, in the place of the new tail and beside it |
| `lost` (tests) | a missing tail | kernel-checked |
| `swap_same`, `swap_differs` (tests) | delivery: positive and adverse clients | kernel-checked: all orders for two pairs of programs |
| `scripts/rep79/analysis.py` | brief: multiplicity of each deletion and support | program with assertions, separate from the search |
| `scripts/rep79/local.rs` | brief: a bounded local exact search | untrusted; its negative results are about parts only |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP79.txt` |
