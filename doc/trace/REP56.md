# Step REP56 (December 2026): a node bound from the source when there are calls

Brief `doc/TASK-LEAN-AFTER-754.md`, REP56 (PR 811). Report `doc/reports/REPORT-REP56.md`. Base `ebae4568`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Body`, `Defs` | brief: a finite nonrecursive fragment; explicit call-depth assumptions | definitions: a text over `m` definitions calls only those, and each definition only earlier ones; recursion doesn't typecheck |
| `Cost`, `Body.cost`, `Defs.cost`, `Body.nodes` | brief: a node bound before dynamic labels are allocated; D12 | definitions on texts without labels, one summary for each definition |
| `Raw.rename` and its lemmas, `Body.inline`, `Defs.inline`, `*_inline`, `*_flat` | the link to REP35, REP36 and REP44 | theorems: bound, term, results and check of the written-out program are the same |
| `Body.trans`, `Body.runFrom` | labels from the next free one on, in one pass; Q22 | definition; `runFrom_flat` |
| `Body.enough` | brief: absence of a budget cut | theorem, for every fuel, place and first label |
| `Body.next_eq`, `Body.call_next`, `Raw.trans_next` | brief: the first label after the call | theorems; `next_label`, `next_after` (tests) |
| `Body.count` | the count, with the check on the source; D23, D24 | theorem |
| `Raw.need_erase`, `Raw.nodes_erase`, `Call.strip`, `Call.nodes`, `Call.erase_expand`, `Call.enough`, `Call.count_nodes` | brief: use REP40 with REP36 and REP35 | theorems for the names `k :: c :: s` that REP40 makes at run time |
| `shared_two`, `not_run`, `levels`, `at_head` (tests) | brief: a shared argument against two calls to a coin, a dead body, nested calls | `Cleap/Tests/REP56Depth.lean` |
| `wrong_label`, `unread`, `no_fuel` (tests) | brief: no count from absence of a cut alone | the same file |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP56.txt` |
