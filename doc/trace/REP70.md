# Step REP70 (December 2026): two fields and two environments, which tests decide

Brief REP70 of `doc/TASK-LEAN-AFTER-811.md` (#867). Report `doc/reports/REPORT-REP70.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `On`, `on_client`, `on_fields`, `sameEnv_on` | brief: use the environment itself as a client argument to transport shared tests; Q22 | theorems, for an environment of any type; `common_shared` of step REP60 does the transport |
| `ends`, `ends_first`, `ends_same`, `ends_order` | the number of runs with given values doesn't depend on the order of the demands | theorems about readings |
| `Stage`, `not_late` | the fields end at the same time in both programs | theorem |
| `order_from_result`, `fewer_envs` | brief: determine which environment-only orders suffice before comparing pieces | theorems, for any number of fields |
| `candidates` (tests) | brief: state the candidate probe universe before claiming minimality | 15 orders, all there are (`all_candidates`); 34 with at most two runs |
| `six_decide`, `which`, `minimal`, `least_ten` (tests) | the least number of tests, and all sets that decide | theorems, for all sets of the 15 |
| `apart` (tests) | separating pairs | 13 pairs, kernel-checked |
| `apart_joint` (tests) | brief: a pair agreeing on all marginal values but differing jointly | kernel-checked |
| `two_tosses`, `swapped`, `ignoring` (tests) | brief: the two-toss construction, swapped demand order, a client ignoring one field | kernel-checked |
| `least_nine`, `environments_stay` (tests) | brief: attempt to trade some shared tests for reruns | theorems; the upper bound of nine is open, with the first obstruction in the report |
| `scripts/rep70/two.py` | a second reading of the claims that shares no code with Lean | program with assertions |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP70.txt` |
