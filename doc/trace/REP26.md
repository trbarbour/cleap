# Step REP26 (December 2026): five generated observations of one closed pair of bits

Brief `doc/TASK-LEAN-AFTER-562.md`, REP26. Report `doc/reports/REPORT-REP26.md`. `T` is `Cleap/Tests/REP26Five.lean`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Marked`, `tr_marked`, `seenTerm`, `target_seenTerm`, `seenFollows_iff` | brief: combine REP17 with REP11 and REP20; the lemma that was missing | `Fifth.follows_term`, used by every theorem on rounds |
| `covers_iff_see` | brief: REP9's exact observation family; REP17's table premise in REP11's words | `missing_place`, `wrong_place` (T) |
| `Fifth`, `exposes_iff`, `Fifth.of_eq` | brief: a constructor observation with its own exposure equations and place table | `inFifth`, `outFifth`, `lateFifth` (T) |
| `Five`, `Five.shown` | brief: four proofs indexed by a common term, plus the fifth | `inFive`, `outFive`, `lateFive` (T) |
| `Observes`, `Shown`, `Shown.iff_clients` | brief: don't assume common choice numbering | `late_same`, `lateShown_same` (T) |
| `five_iff_clients`, `five_iff_up`, `ClientsAgree` | brief: both implications to the source clients; D24, D33, Q22 | `diagonal`, `late_same` (T) |
| `Fifth.fits_iff`, `Fifth.follows_iff` | brief: replacing only the fifth | `inside_refused`, `late_fits`, `late_not_indexed`, `borrowed_four` (T) |
| `Five.Complete`, `rounds_iff_clients`, `Fifth.equal_budget` | brief: a cut round | `cut_round`, `late_rounds`, `rounds_tell` (T) |
| `outWild`, `inWild`, `own` (T) | brief: a wildcard; provenance apart from behaviour | `wild_refused`, `wildFive`, `wild_same` (T) |
| No command, no general theorem on generated clients | brief: no command | the queries use the `#logic_follows_match` of step REP6 |
| Axioms: `propext`, `Quot.sound` at most | L13, D29 | `#print axioms` in the three modules |
