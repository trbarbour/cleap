# Step REP8 (December 2026): a written `match`, from its syntax to a proof about the generated query

Brief: REP8 in `doc/TASK-LEAN-AFTER-476.md`. Report `doc/reports/REPORT-REP8.md`. Tests are in `Cleap/Tests/REP8Read.lean` unless another file is named.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `MText.matchPair`, `Slot`, `Occurrence`, `MBlock.occurrences` | item 1: both binders, source offsets and the occurrence, recorded before a projection | the `…Match` tables by hand, `wLayout` |
| `readMBody`, `readPattern`, `readArm`, `theOccurrence`: functions of the syntax alone | item 1: a syntax-only reading, accepted patterns, refusal positions | `Cleap/Tests/REP8Refused.lean`, first two sections |
| `Binds`, `field?` | item 1: wildcards and shadowing | `wShadow`, `wInner` |
| `MStands`, `MBlock.candidate_iff` | item 2: the text-to-candidate theorem and its premise; D27, D33 | proof; `needs_nodup`, `relabelled_not` |
| `MBlock.occurrences_proj` | item 2: the occurrence tied to the term | proof |
| `Block.candidate_toM`, `#same_reading` | brief: the existing commands as controls | proof; three texts read by both readers |
| `declaredAsM`, `opensPair`, `checkMBodies` | item 2: the declared binding structure, compared independently; Q16 | the three macros and `swapMatch` in `REP8Refused.lean` |
| `tie`, `addReads` | item 2: the generated function and arm tied to the occurrence, five equations at zero and successor | `q.follows.reads` written out; the functions of other definitions in `REP8Refused.lean` |
| `prove` | item 2: the query follows the recovered term at every level; Q22 | the four programs of item 3; `sndOut_places` |
| Four kinds of failure | item 3: refusal, correspondence, mismatch and incomplete search apart | `REP8Refused.lean` |
| `hole_zero` | item 3: the boundary at level zero | proof |
| Checkpoint `"reads"` between helper and theorem | item 4: retry after a failure between them; CR1, CA1 of `doc/CHECKS.md` | `Cleap/Bridge/E5Fixtures/REP8Written.lean` |
| `either` | item 4: how to tell several occurrences apart later | proof; report, section 6 |
| Axioms: `propext` at most for texts, with `Quot.sound` for answers | L13, D29 | `#print axioms` in the modules, `scripts/classical-free/REP8.txt` |
