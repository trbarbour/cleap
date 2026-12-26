# Step REP76 (December 2026): the small agreement proof, generated

Brief `doc/TASK-LEAN-AFTER-867.md`, REP76 (PR 928). Report `doc/reports/REPORT-REP76.md`. Base `a5558f9c`, which has REP67 (PR 888).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `ofTm`, `branch`, `plain`, `at1` | brief: a fixed fragment; the text comes from the query, not from the client | definitions on the terms of `source%`; `both_differs` (test) shows that a check in `branch` is needed |
| `Raw.known`, `learn`, `given` | brief: substitution | `known_outcomes`, `known_alloc`, `given_ways`, `given_world`, `given_nodes`: the substitution changes neither the ways nor the numbers |
| `Follows`, `Follows.count`; D23, D24 | brief: the count of REP67 from the generated proof | theorem, for every place, positive fuel and budget from the bound on |
| `Sim` and its rules, `isTest`, `ensure_ref` | brief: explicit proof combinators | theorems, one for each construct |
| `Sim.bind` | brief: sharing | theorem: the shared part is proved once, and the body for any value |
| `agreement%`; D42 | brief: a private metaprogram that gives a kernel term, at every fuel and supply | `echo_follows`, `again_follows`, `one_follows`, `two_follows`, `or_follows`, `equal_follows` (tests) |
| `reads` | brief: final demand | `or_count`, `wrong_match`, `equal_open` (tests) |
| `echo_count`, `again_count`, `one_count`, `or_count` (tests) | brief: at least two fresh generated examples | the numbers come from the source; `runs` checks them from outside |
| `other_sharing` (test) | brief: reject an altered sharing point | the message of `agreement%`, and the refutation of the statement |
| `wrong_match` (test) | brief: reject a misplaced final match | refused by `reads`, although agreement holds |
| `other_world` (test) | brief: reject a wrong world | refused at the count |
| Four modules, queries and client apart | common delivery: an importing client | `Cleap/Tests/REP76Queries.lean` has no proof and imports nothing of this step |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP76.txt` |
