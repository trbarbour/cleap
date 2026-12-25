# Step REP14 (December 2026): inserting a closed program agrees with naming its code first

Brief `doc/TASK-LEAN-PARALLEL-478.md`, REP14 (PR 501). Report `doc/reports/REPORT-REP14.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Ren`, `rename`, `Image`, `Sub`, `subst`, `inst` | brief, item 1 (capture-avoiding weakening and substitution, typed) | the types of `Var`; `moved`, `captured` (tests) |
| `rename_subst`, `subst_rename`, `subst_id`, `inst_there` | brief, item 1 (the laws of substitution) | used by `Like.past`, `Place.subst_call` |
| `weak`, `rename_weak`, `subst_weak`, `weak_closed` | brief, item 1 (a closed piece in any context) | `Place.plug` |
| `Like`, `LikeState`, `eval_like`, `observe_like` | brief, item 2 (an evaluator equation, with waiting place, unused suffix and events); D24 | `eval_inst`, `inst_agree` |
| `eval_inst`, `inst_agree`, `inst_agree_below` | brief, item 2 (one use, a second use, an ignored branch, an unrelated binding) | `beside`, `beside_runs`, `shared_inside`, `skipped` (tests) |
| `shadow_agree`, `one_place`, `relabelled`, `two_runs`, `shared_inside`, `skipped` (tests) | brief, item 3 (shadowing, surrounding choice, two coins at one place, a skipped invocation, a shared coin read twice) | `Cleap/Tests/REP14Cases.lean` |
| `share_fails`, `share_fails_one_hole` (tests) | brief, item 3 (code isn't sharing); item 1 (one syntactic hole, references to code, uses of a shared value) | the same file |
| `numbers_shift`, `numbers_apart` (tests), `inst_target` | brief, item 3 (literal identities shift; what survives); D7, D8 | the same file; `outcome_iff` of step REP5 |
| `Place`, `Place.client`, `Place.agree`, `places_iff`, `places_bits`, `inst_clients` | brief, item 4 (a hole below a binder, the exact grammar); Q22 | `nested_places` (test) |
| `open_pieces` (test) | brief, item 4 (an explicit boundary) | the same file |
| The import of `Cleap.Bridge.REP14Insert` in `Cleap/Bridge/E9Tests.lean` | J3 of `doc/TASK-E5.md`: every bridge module is seen by the registration check | `#registration_complete` |
| Axioms: `propext`, `Quot.sound` at most | brief, common instructions; L13 | `#print axioms` in the tests, `scripts/classical-free/REP14.txt` |
