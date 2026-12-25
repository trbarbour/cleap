# Step REP28 (December 2026): how much of REP24's count survives one finite guard

Brief `doc/TASK-LEAN-AFTER-588.md`, REP28 (PR 625). Report `doc/reports/REPORT-REP28.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `satisfying`, `valuedIf` | brief: satisfying total assignments defined independently of search | definitions on `Total W` and `sem` only; `apart` (test) |
| `part`, `one_part` | brief: intersect each occurrence's completions with the guard; prove disjointness; D24 | theorem; `cut_down`, `not_the_share` (tests) |
| `count_guarded`, `searchAt_part` | brief: an exact weighted count for complete successful observations | theorems on `KicsLean.searchAt`; `by_parts` (test) |
| `parts_total`, `unplaced`, `unplaced_no_value` | the balance with the assignments that a guard refuses; Q22 | theorems; `ledger` (test) |
| `bounds_guarded`, `placed_later`, `bounds_later` | brief: for a cut retain the waiting contribution or a proved bound; D12 | theorems; `cut_bound`, `stopped` (tests) |
| `Linked`, `region_share`, `LinkedTree`, `treeB`, `searchAt_guarded` | brief: a real runtime link | theorems on `KicsLean.searchAt`; `rows`, `assignments`, `maps` (tests) |
| `guard_first`, `posted`, `valued_guard` | brief: a real runtime link for one guard | theorems; `two_ways`, `first` (tests) |
| `meet_sat` | brief: state precisely which guard operation is missing | theorem; `no_bindings`, `no_product` (tests) |
| `same`, `sameChosen`, `sameRead`, `sameTwice`, `never`, `three` (tests) | brief: equal unread bits, repeated read, unused third bit, equal-valued alternatives, false guard, cut | `Cleap/Tests/REP28Guards.lean` |
| `uneven`, `cycle` (tests) | common delivery: an adverse control for each premise of the product | the same file |
| The import of `Cleap.Bridge.REP28Runtime` in `Cleap/Bridge/E9Tests.lean` | J3 of `doc/TASK-E5.md`: every bridge module is seen by the registration check | `#registration_complete` |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP28.txt` |
