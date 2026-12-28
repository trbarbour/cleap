# Step REP131B (December 2026): no two extra lists, if the lists for one part are complete

Follow-up of brief REP131 in `doc/TASK-LEAN-AFTER-1201.md` (PR 1258). Report `doc/reports/REPORT-REP131B.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `claims0` to `claims5`, `certs…`, `proved…`, `holds` | REP131: checked certificates | in the kernel; `scripts/rep131b/claims.txt`, `scripts/rep126/certificate.rs` |
| `main`, `single`, `finals`, `single_hold`, `finals_hold` | which claims refute, and which give words | theorems |
| `known`, `ends`, `refused`, `covered`, `known_sound`, `ends_sound`, `refused_sound` | step REP131's ways, found by the check, so no list of steps has to be kept | theorems |
| `five`, `once`, `near`, `mem_near`, `fitsAll`, `short`, `inputs` | REP131: the pairs as explicit inputs, from the lists that step REP121 prints | theorems, `counts` |
| `inputs_refused`, `no_pair` | the 124 pairs that steps REP126 and REP131 leave | theorems without premises |
| `Five`, `Six`, `no_named`, `no_final` | common rules: every conditional result shows its premises; REP129 joins them | theorems with the premises `Five` and `Six` |
| `counts`, `each_needed`, `words_needed`, `lost` | refusal controls | in the kernel |
| `Audit/examples/Cleap.*.REP131B*.entry` | E4, I10.3: every module has one category; nothing in the library uses the study | `lake exe inventory` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the tests, `scripts/classical-free/REP131B.txt` |
