# Step REP74 (December 2026): a second search for an absent tail

Brief `doc/TASK-LEAN-AFTER-867.md`, REP74 (PR 928). Report `doc/reports/REPORT-REP74.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Surplus`, `surplus_of` | brief: case A, with its quotas | definition by counting; `four₃_ok`, `four₄_ok` |
| `Surplus.face`, `Surplus.three` | brief: faces of the absent word | theorems |
| `Complete` | brief: check supplied tables as finite data and state the residual completeness premise | a premise of `only_empty`; `six_tight` |
| `normal_form`, `faces_there`, `choices` | brief: overlap counts, reversed middle omission | theorems, for both orders at once |
| `Hint`, `sift`, `Plan` | brief: validate all overlap counts | `plan_ok`, `counts`, in the kernel; `scripts/rep74/check.py` for the review's numbers |
| `Bit`, `Entry`, `Clause`, `Book`, `Case.ok` | brief: a new checker, a compact contradiction trace for each boundary | `cases_ok`, `first_case`, `last_case`, in the kernel |
| `sift_sound`, `Case.sound`, `Plan.covers` | the checker loses no table | theorems |
| `absent_nil`, `only_empty` | brief: reproduce case A; keep the empty case separate | theorems; the conclusion is `w = []` |
| `REP74Find` | generated data isn't stored; the certificates are too large to write by hand | not trusted: the kernel checks what it finds |
| `scripts/rep74/check.py` | brief: an independent search, the six tables, the 1,308 attempted completions | exhaustive search |
| `four₃`, `four₄`, `not_for_four` | brief: a smaller positive instance | theorems |
| `omitted_branch`, `omitted_case`, `omitted_faces`, `false_quota`, `false_second` | brief: a deliberately omitted branch, a false quota | the check refuses them, in the kernel |
| `Audit/examples/Cleap.*.REP74*.entry` | E4, I10.3: every module has one category; nothing in the library uses the study | `lake exe inventory` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the tests, `scripts/classical-free/REP74.txt` |
