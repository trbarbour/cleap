# Step REP77 (December 2026): the world of a count from its source

Brief `doc/TASK-LEAN-AFTER-867.md`, REP77 (PR 928). Report `doc/reports/REPORT-REP77.md`. Base `a5558f9c`, which has REP69 (PR 893).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Src`, `inside`, `Src.lift` | brief: a finite fragment of REP69 | definitions, typed by the unknowns in scope |
| `world`, `Src.typed`; D24 | brief: the world and the typing evidence from the source, before early stopping | theorem for every text: names once, scoped, every path fits |
| `Src.hands`, `ext_new` | a text may match an unknown twice, with an arm that contradicts the first match | theorem; `again_whole` (test) shows that a check of the term refuses such a text |
| `Src.eval`, `Src.ways`, `Src.valued`; Q22 | common delivery: an exact observation, that of the source | theorem; `source_counts` (test) |
| `Fault`, `audit`, `counted`, `missing_refused` | brief: omitted entries can't be hidden behind zero waiting mass | theorem for every budget; `omission_found`, `refused` (tests) |
| `extra_refused` | brief: a stale name | theorem; `stale`, `staleEmpty` (tests) |
| `counted_raw`, `counted_exact`, `counted_whole`; D12, D23 | brief: raw cut, exact count and the guarantee about the full traversal, kept distinct | three theorems; `three_answers` (test) has cases where they differ |
| `fitsAll`, `fitsAll_whole` | brief: a cut before a malformed path | theorem; `bent_not_whole`, `term_only` (tests) |
| `hollowS`, `belowS`, `siblingS` (tests) | brief: an empty nested type against an inhabited sibling | `rows`, `below_exact`, `sibling_exact` |
| `counted_full`; `overhead`, `no_gain` (tests) | brief: overhead when all types are inhabited | theorem, and counts of nodes, weighings and looks |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP77.txt` |
