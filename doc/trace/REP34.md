# Step REP34 (December 2026): the five observations of one text, produced with their evidence

Brief `doc/TASK-LEAN-AFTER-625.md`, REP34. Report `doc/reports/REPORT-REP34.md`. `T` is `Cleap/Tests/REP34Five.lean`, `R` is `Cleap/Tests/REP34Registration.lean`; the families are in `Cleap/Tests/REP34Made.lean`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `produceFive` (`REP34Producer`) | brief: a test-only producer from one text, retaining one record | six families in `REP34Made`, four more texts in T |
| `addText`: `p.text`, `p.written`, `p.term`, `p.read`, `p.place` | brief: one record; claims that require the text | `nest_places`, `one_term_two_places` (T) |
| `addEvidence`: four `follows`, `p.seen.tests`, `p.five` | brief: the four match obligations, table and constructor evidence | `same_terms`, `same_answers`, `same_table` (T), against REP26's handwritten bundles |
| `Five.assemble`, with `origins_placeOf` and `covers_of_placed` | no table by hand; D24, Q22 | `same_table` (T) |
| `p.place`, by `Block.candidate_place` (REP30) | from the table to the operator of the text | `nest_places` (T) |
| The inspector as the last step | brief: run the inspector last; the review: outside the logical justification | `onlyInspector` (T); `refusing` (R) |
| `levels`, `checkLevel` (T) | brief: separate text, common structure and checked behaviour; borrowed and wildcard families; a record attached afterwards | the table itself |
| `far`, `wide`, `charactersBefore` | brief: whitespace, multibyte offsets | `one_term_two_places`, `far_same`, the comparison of bodies (T) |
| `forged`, `forged_place` | the review: agreement can't certify historical authorship | proved |
| `Declare`, `Inspector`, `declareFrom`, `declareWild`, `declareTwice` | adverse controls: which step stops which queries | `stops` (T) |
| `atomically`, `checkpoint "queries"` | brief: injected late failure, complete rollback, retry; CA1 | four `#e8_rollback`, `refusing`, `turned`, `taken` (R) |
| `account` | brief: registration; CR1 | `reg`, also with a dropped record (R) |
| `compiled` | a client may compute with what is produced | `#guard` (T) |
| `scripts/rep34/cost.py` | brief: handwritten obligations removed and build cost | report, section 7 |
| No command | brief: no new public command | the producer is a function in a test module |
| Axioms: `propext`, `Quot.sound` at most | L13, D29 | `#print axioms` in the bridge module and T |
