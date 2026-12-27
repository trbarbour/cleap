# Step REP86 (December 2026): which of two last fields needs a test of its own

Brief `doc/TASK-LEAN-AFTER-928.md`, REP86 (PR 976). Report `doc/reports/REPORT-REP86.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Mutual` | brief: the uniform premise for each state | definition; `same_coin` shows why both parts are needed |
| `one`, `two`, `later_last`, `later_two` | brief: actual tree observations | theorems: the client's trees depend on the form only |
| `fixed`, `no_toss`, `Early`, `form_inj`, `two_eq` | brief: can one of the two orders be omitted | theorems |
| `both_last` | brief: the same | theorem, for each order of the other fields |
| `lastOf`, `pair_facts`, `pair_in`, `minus`, `fewer_decide`, `saves` | what the lemma is for: fewer than 57 orders (REP75, section 6) | theorems |
| `four_open`, `mixed` | brief: four fields; a field with one value in one state and both elsewhere | theorems, for all clients of the source language |
| `Wide`, `apart` | brief: test the weaker union over states | in the kernel, over 261 orders |
| `alone`, `same_coin` | adverse controls | in the kernel |
| `scripts/rep86/search.py` | brief: can one of the two be omitted, without a premise | finite search |
| Private copies of `Ext`, `read_known`, `bind_bind` and others | brief: no REP75 import, no fixed hash equality | theorems |
| `Audit/examples/Cleap.*.REP86*.entry` | E4, I10.3: every module has one category; nothing in the library uses the study | `lake exe inventory` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the tests, `scripts/classical-free/REP86.txt` |
