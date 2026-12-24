# Step REP7 (December 2026): the source term of a generated query, read from its text

Brief: REP7 in `doc/TASK-LEAN-AFTER-451.md`. Report `doc/reports/REPORT-REP7.md`. Tests are in `Cleap/Tests/REP7Read.lean` unless another file is named.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `readBlock` and its parts: total functions of the syntax, with no environment | brief: a reader before simplification, no hooks into elaboration; Q16 | texts and offsets by hand (`wShared`, `wLayout`) |
| The refusals of `readBlock` and `Refusal` | brief: declared syntax and refusal rules; item 3, ambiguous syntax | `Cleap/Tests/REP7Refused.lean` |
| `Text`, `Decl`, `Block`; a block is never empty | item 1: written syntax, assigned positions | the text of `wShared` by hand |
| `Block.origins`, `Block.originOf` | item 1: a separate origin record, a specified traversal | `…Origins` tables, `wNest` |
| `Pos`, `Invocation`, `KicsLean.ID` | item 1: position, invocation and decision apart | `wBoth`, `wSwap` |
| `Block.candidate`, `Block.source` | item 1: a typed C6 candidate; D24 | equal to `p3`, `p4`, `p5`, `twice` |
| `Stands`, `Block.candidate_iff` | item 2: a structural preservation lemma; D27, D33 | proof; `relabelled_not`, `unusedM` |
| `Text.resolve_rename` | item 3: alpha-renaming | proof; `wAlpha` |
| `#logic_follows q against q.written.source` | item 2: the candidate against the real lift; Q22 | each program; the refuted readings |
| `agreesOn`, `frozen_events` | item 2: frozen origins, the first demanded event | `two_places`, `relabelled_fails`, `merged` |
| `declaredAs`, `checkBodies` | item 3: the gap between text and declared body; Q16 | the exchanging macro in `REP7Refused.lean` |
| `#logic_written`, atomic, one recorded definition of its own | `doc/STREAMS.md`, delivery; CR1, CA1 of `doc/CHECKS.md` | `Cleap/Bridge/E5Fixtures/REP7Written.lean` |
| `viaRedex`, `viaLet`, `twoCalls` | item 3: regression or named boundary; D27 | `Cleap/Tests/REP7Refused.lean` |
| Axioms: `propext` at most for the lemma, with `Quot.sound` for `frozen_events` | L13, D29 | `#print axioms` in the modules, `scripts/classical-free/REP7.txt` |
