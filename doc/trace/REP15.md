# Step REP15 (December 2026): one generated conditional as a consumer

Brief `doc/TASK-LEAN-PARALLEL-478.md`, REP15. Report `doc/reports/REPORT-REP15.md`. `T` is `Cleap/Tests/REP15Cond.lean`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Arms` | brief, item 1: equations of the generated matcher at zero and a successor; failure, cut, choice, guard | `lazyQ_is`, `fail_case`, `cut_case`, `choice_case`, `guard_case` (T) |
| `askBit`, with `none` for an unknown | brief, item 1: unknowns excluded explicitly | `unknown_zero`, `unknown_succ` (T) |
| `Arms.obs_eq`, `Arms.step`, `Arms.step_iff` | brief, item 2: the selected continuation, laziness of the other branch; D24, D33 | `unselected`, `unselected'`, `exchanged_refuted` (T) |
| `At`, `refineRow`, `trCond`, `trCond_at`, `follows_of_cond` | brief, item 2: one comparison for all levels, the branch rule in general; Q22 | `lazyQ_follows`, `againQ_is`, `aliasQ_is`, `again_not_alike` (T) |
| `target_ite` | brief, item 2: supply to the condition and the selected branch | `both_round` (T) |
| `Conditional.round_level` | brief, item 3: sufficient and truncated budgets at every level | `lazy_round`, `lazy_cut`, `unused_cut`, `exchanged_cut` (T) |
| `known_target`, `ite_literals` (T) | brief, item 3: an unsupported proof against a refuted claim | `same_follows`, and the kernel's refusal of `bareT` (T) |
| `Conditional` | brief, item 4: the interface of a later command | the nine claims of T |
| `condUse`, `checkConditional` | brief, item 4: a name check independent of reduction | `claimed` with `bothQ.M1.L`, `renamed`, `nestedQ` (T) |
| Axioms: `propext`, `Quot.sound` at most | L13, D29 | `#print axioms` in the modules, `scripts/classical-free/REP15.txt` |
