# Step REP30 (December 2026): the written origin of five generated observations

Brief `doc/TASK-LEAN-AFTER-588.md`, REP30. Report `doc/reports/REPORT-REP30.md`. `T` is `Cleap/Tests/REP30Origin.lean`; its fixtures are in `Cleap/Tests/REP30Made.lean`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `produce`, `definition` (`REP30Tools`) | brief: a test-only producer over one named, closed pair | `out`, `ins`, `far`; a failure leaves nothing (`turnedToo`) |
| `p.text` | brief: an origin record created at generation; the smallest missing metadata | `one_term` and the comparison of `out` with `far` (T): without it the place is lost |
| `inspect`, `Refusal` | brief: say which names, syntax, generated bodies and place mappings are checked | one refusal for each part (T) |
| `read`, `operatorAt` | syntax and places; REP7's reader is reused | `refused` (T) |
| `differ`, `written`, `withoutMatchers` | generated bodies; no definitional equality | `doubled`, `loose`, `mixed` (T) |
| `slot`, `holds` | REP26's interface, by names as in step REP15 | `borrowed`, `wild`, `twice`, `aliased`, `moved`, `borrowedFive`, `wildFive` (T) |
| `observed`, `pairOf`, with `REP15Name.uses` | brief: what can be reconstructed after elaboration | `borrowedHand`, `wildHand`, `outHand` (T) |
| `Block.candidate_place`, `Five.place_written` | place mappings, from an identity to the text; D24, Q22 | `out_place` (T) |
| `candidate_moved`, `no_offsets` | brief: a counterexample where the source identity is erased | `one_term` (T) |
| `harmless`, `moved_programs` (T) | brief: behaviourally admissible substitution need not count as provenance | proved |
| Module of the record, expected text | brief: a stale imported body | `stale`, `bare`, `out` with another text (T) |
| No command, no extension | brief: no production command or extension of trusted evidence | the tools are functions in a test module |
| Axioms: `propext`, `Quot.sound` at most | L13, D29 | `#print axioms` in the bridge module and T |
