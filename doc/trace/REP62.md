# Step REP62 (December 2026): no normalized tight table for seven fields

Brief `doc/TASK-LEAN-AFTER-811.md`, REP62. Report `doc/reports/REPORT-REP62.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Tight`, `Normal` | brief: define normalized tables directly with increasing pairs; assume normalization explicitly | definitions; Q22 |
| `tight_of_least` | note: a least list of tails is such a table | theorem, by REP53's `one_each` and `nodup` |
| `Tight.onto` | note: words inside a subset are a tight table again | theorem, for any renaming |
| `Search.run`, `search` | brief: rebuild the deletion search | definitions; the certificate only chooses the order |
| `fits_push`, `run_sound`, `search_complete` | brief: a proof that no completion is skipped | theorems |
| `run_all`, `search_tight`, `search_exact` | the note's final recheck of each table | theorems: what is returned is a normalized tight table |
| `three`, `found_four`, `found_five`, `found_six` (tests) | note: 1, 3, 21 and 6 tables; brief: finite certificates | kernel-checked |
| `separated`, `signatures_apart` (tests) | brief: disjoint signatures at positions 1 and 3 | theorems |
| `no_seven`, `more_than_least` (tests) | note: the bound for seven isn't reached | theorems, for normalized tables |
| `lost`, `lost_end`, `served`, `early` (tests) | brief: reject a lost branch | kernel-checked for each entry of the certificate for four |
| `repeated` (tests) | brief: reject a repeated deletion | theorem for any tight table |
| `collision` (tests) | brief: the right histogram with a collision | kernel-checked |
| `reversed` (tests) | brief: normalization is an assumption | kernel-checked |
| `scripts/rep62/certificate.rs` | finds the certificates | untrusted |
| `scripts/rep62/tables.py` | a second search that shares no code | program with assertions |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP62.txt` |
