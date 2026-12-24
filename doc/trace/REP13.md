# Step REP13 (December 2026): may private root names be exchanged?

Brief `doc/TASK-LEAN-PARALLEL-478.md`, "REP13" (PR 501). Report `doc/reports/REPORT-REP13.md`. Started from the round's baseline `b3d20536`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Renaming`, `swap`, `swap_fixes`, `swap_moves` | brief, limits (a finite swap that fixes visible roots) and part 1 (the swap and its inverse) | the definitions; `ren_back`, `ren_forth`, `renB_back`, `renB_forth`, `renT_back` |
| `ren`, `renD`, `renM`, `renA`, `renL`, `renB` | brief, limits (suffixes preserved) and part 1 (keys, alias targets, log keys, references) | the definitions; "The swap" in the tests |
| `renS`, `renT` | brief, part 1 (typing context, posts, pending term) | `typeCodeOf_ren`, `preparePost_ren`, `context` |
| `AllT`, `renT_fixed`, `later_fixed` | brief, part 1 (future supplies; explicit freshness premises) | the theorems; report, section 3 |
| `renV`, `joint_ren`, `holds_ren`, `renV_visible` | brief, part 2 (joint satisfaction by reindexing) | the theorems |
| `canon_ren`, `addBinds_ren`, `bprobe_ren` | brief, part 2 (a probe or one binding step commutes on an executable fragment) | the theorems, on the functions that run |
| `bdecide_ren`, `bvisit_ren`, `bbfs_ren` | brief, part 4 (order, refusal and cut claims) | the theorems |
| `wellScoped_ren`, `sameModels_ren`, `good_ren` | needed to apply REP10's theorems after a renaming | used in `step_upTo`, `round_upTo`, `upTo_iff` |
| `SameUpTo`, `SameUpTo.joint`, `upTo_iff` | brief, part 2 (`SameBranch` in one namespace) | the theorems |
| `step_upTo`, `round_upTo` | brief, part 2 (child correspondence for induction) | the theorems |
| `Hidden`, `key_fixed`, `visit_hidden`, `round_hidden` | brief, parts 2 and 3 (independent siblings, each with its own names) | the theorems; `sibling_own` |
| `takes`, `keyed`, `asks` (tests) | brief, part 3 (private-name and guard-key collisions) | `collision`, `collision_renamed`, `keys` |
| `reads` (tests) | brief, part 3 (a term that refers to the old root) | `stale` |
| `aliased`, `aliased'` (tests) | brief, part 3 (an alias to a visible root) | `alias_visible`, `visible_moved` |
| `later`, `first`, `sibling` (tests) | brief, part 3 (a sibling that allocates later; freshness only at the initial map) | `fresh_too_early`, `later_not_fixed`, `fresh_for_both`, `sibling_later` |
| No change of the runtime, no claim about solver labels | brief, part 4 and boundary | no library module in the diff |
| Axioms `propext`, `Quot.sound` at most | L13 | `#print axioms` in the tests, `scripts/classical-free/REP13.txt` |
