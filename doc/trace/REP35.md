# Step REP35 (December 2026): labels that are fresh by construction

Brief `doc/TASK-LEAN-AFTER-654.md`, REP35 (PR 692). Report `doc/reports/REPORT-REP35.md`. Base `790d90cb`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Raw`, `erase` | brief: an unlabelled version of REP31's grammar with binding and sharing | definitions; a program can't name a label, so it can't use one twice |
| `Raw.trans`, `Raw.alloc`, `Raw.trans_eq` | brief: thread a supply through translation | theorem: one pass gives REP31's translation of the labelled program, at every fuel and place |
| `Raw.size`, `Raw.alloc_sites`, `Raw.alloc_disjoint` | brief: disjoint allocation; Q22 | theorems for every program and first label, guards included |
| `draws_sites`, `Raw.alloc_fresh` | brief: `Fresh` | theorems |
| `Raw.outcomes`, `outcomes_erase`, `Raw.erase_alloc`, `Raw.outcomes_alloc` | brief: source outcomes preserved with multiplicity; D23 | theorems: the same list of results in the same order |
| `Raw.run_eq`, `Raw.trans_linked`, `Raw.count_ways` | brief: the landed counting theorem, with settledness and budget explicit; D24 | theorems on `KicsLean.searchAt` |
| `count_erase` | which fresh labels are used doesn't matter | theorem; `relabelled` (test) |
| `shared_apart` (test) | brief: one shared draw against two | `Cleap/Tests/REP35Supply.lean` |
| `nested_count`, `uneven_count` (tests) | brief: nested binders, unequal branches | the theorem and the search |
| `restart`, `restart_erase`, `restart_wrong`, `restart_uneven`, `restart_twins`, `repaired` (tests) | brief: an intentionally reused label | a translation without a supply, on three programs |
| `copies` (test) | common rules: the first failure boundary | a part labelled once and used twice |
| `same_labels`, `translations_raw` (tests) | brief: existing examples, with no claim about the generator | REP31's seven programs; six generated queries |
| `unread`, `too_few` (tests) | the premises that are left | each fails alone |
