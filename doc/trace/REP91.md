# Step REP91 (December 2026): one count for a generated query, from its text to its typed world

Brief `doc/TASK-LEAN-AFTER-928.md`, REP91 (PR 976). Report `doc/reports/REPORT-REP91.md`. Base `99c108b0` (PR 970), which has REP76 (PR 933) and REP77 (PR 937).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `opened`, `matched`, `body`, `joined` | brief: a shared generated fragment, without extending either language | a partial translation; `not_shared` for its border (test) |
| `Alike`, `test_test`, `opened_probe`; D24, D42 | the terms of the two steps differ in the names of guards | theorem, at every positive fuel |
| `joined_search`, `joined_client` | brief: the count at one explicit round | theorems, at the root, every positive fuel and budget |
| `flat`, `joined_world`; D23 | brief: the correspondence of worlds | theorem, names, order and sizes |
| `joined_ways` | the two texts mean the same | theorem, by enumeration of the inputs in the same order |
| `countQuery`, `Refusal`, `countQuery_exact`, `countQuery_reply`, `countQuery_total` | brief: connect the agreement proof to the typed world and its count | theorems; the fuel `n + 1` is in the client's type |
| `countQuery_refused` | brief: a wrong world | theorem; `wrong_world`, `believed`, `idle_needed` (tests) |
| `early` (query) | brief: a partial path | `early_path`, `early_count`, `one_count` (tests) |
| `unread`, `read`, `asked` (queries) | brief: a changed final demand | `no_demand`, `other_demand`, `other_text` (tests) |
| `no_fuel`, `other_place` (tests) | brief: the first incompatible name, fuel or reader assumption | `Cleap/Tests/REP91Client.lean` |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP91.txt` |
