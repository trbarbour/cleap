# Step REP18 (December 2026): what must be observed of a piece with one free shared bit

Brief `doc/TASK-LEAN-PARALLEL-501.md`, REP18 (PR 526). Report `doc/reports/REPORT-REP18.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `alone`, `with_x`, `with_x_after`, `two_calls`, `own_coin` (tests) | brief, item 1 (`x` against a fresh coin at one place, alone and in a pair with `x`; two calls that read one `x`, item 3); Q22 | `Cleap/Tests/REP18Open.lean` |
| `pack`, `opened`, `packed`, `opened_agree`, `packed_agree` | brief, item 2 (environment and result as one shared pair; sharing, binding and labels) | equal target programs and places, through `agree_of_target` |
| `Tm.wk`, `tr_wk`, `place_wk` | the same; no imported substitution theorem (item 4) | used by both theorems |
| `fixed_iff`, `fixed_bits_iff`, `ignored` | brief, items 2 and 3 (a finite basis for a fixed closure; the ignored clause) | `needs_y`, `needs_xy`, `needs_yx`: none can be left out |
| `pack_is_not_code` (test) | brief, item 2 (why fresh execution breaks the encoding) | the same file |
| `Exp`, `Step`, `Sub`, `tr_sub` | brief, item 4 (all environments): the piece in `d` and with a coin in place of `x` go step by step; D33 | `Setting.steps`, `Setting.sim` |
| `Setting`, `Joint` | D7, D8 (identities apart from places; regions apart from each other) | the instance in `code_envs` |
| `Tm.Avoids`, `place_avoids` | brief, item 1 (the allowed environments exactly): the coin's place is its own | `place_must_be_own` |
| `every_environment`, `one_test` | brief, items 3 and 4 (necessity and sufficiency; quantification over environments and clients) | `again_is_x`, `pair_needs`, `pair_needs_whole` |
| `run_two`, `shared_once`, `assoc_agree` | the same, for a client that shares the result; tied to C6's evaluator by `eval_sim` | `shared_envs` |
| `deterministic`, `not_from_values`, `not_from_one` (tests) | brief, items 3 and 4 (an environment without choices, one that waits; a fixed closure isn't all) | `Cleap/Tests/REP18Open.lean` |
| `scripts/rep18/enumerate.lean` | brief, item 3 (a bounded and documented enumeration) | report, section 6 |
| The import of `Cleap.Bridge.REP18Envs` in `Cleap/Bridge/E9Tests.lean` | J3 of `doc/TASK-E5.md`: every bridge module is seen by the registration check | `#registration_complete` |
| Axioms: `propext`, `Quot.sound` at most | common brief; L13 | `#print axioms` in the tests, `scripts/classical-free/REP18.txt` |
