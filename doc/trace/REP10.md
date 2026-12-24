# Step REP10 (December 2026): may a branch change its map and keep its log?

Brief `doc/TASK-LEAN-AFTER-476.md`, "REP10" (PR 476). Report `doc/reports/REPORT-REP10.md`. Started from main `c524fd6`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Joint`, `SameJoint` | brief, part 1 (joint satisfaction by the actual map and `AtomLog.AllTrue` at one valuation; the same visible unknowns; explicit scoping) | the definitions; `left` and `right` are the scoping |
| `SameProbe`, `SameValue`, `SameDecision`, `Pointwise` | brief, part 1 (observation of rejection, cut and each successor; order, multiplicity and representatives) | the definitions; `SameValue.sem`; report, section 2 |
| `SameJoint.addBinds`, `SameJoint.append` | brief, part 2 (a shared well-scoped binding list; a common atom; the hypotheses of each) | the theorems |
| `left`, `right`, `guarded` (tests) | brief, part 2 (does joint agreement suffice for refusal when the log excludes every model?) | `empty_joint`, `empty_valid`, `empty_refusal`, `empty_seen`, `empty_apart` |
| `Dead`, `JointStep`, `SameJoint.both_succeed` | brief, part 2 (empty model sets against identical outcomes) | the theorems; the example after `empty_apart` |
| `SameBranch`, `SameBranch.addBinds`, `SameBranch.append` | brief, part 2 (a stronger usable relation) | the theorems; `SameBranch.joint`, `SameBranch.holds` |
| `sameModels_iff`, `sameBranch_iff`, `describe`, `Kind` | brief, part 2 (is the relation stronger than needed?) | the theorems |
| `Cross`, `grow`, `length_iff` | needed by `probe_same`: representatives, and whether a guard extends the map | `Cross.decision`, `check_same`, `resolve_same` |
| `probe_same`, `preparePost_same`, `step_same` | brief, part 3 (one real transition; every resulting branch accounted for) | the theorems, on `bprobe` and `bdecide` |
| `log`, `pick` (tests) | brief, part 3 (both directions of an alias) | `alias_same` and its examples |
| `correlation`, `logs_differ`, `keys_differ` (tests) | brief, part 3 (equal marginals; equal maps with different logs) | the theorems |
| `queue`, `queue'` (tests) | brief, part 3 (an unexamined sibling) | `sibling_needed`, and the example with one sibling on both sides |
| `mine`, `yours`, `Shown` (tests) | brief, part 3 (a private-name collision before any hiding rule) | `hidden_agree`, `collision` |
| `bbfs_same`, `replace_branch` | brief, part 4 (client theorem; conditions for iteration) | the theorems; report, section 5 |
| `pairs`, `field` (tests) | brief, part 4 (precise limit) | `opened_holds`, `opened_seen` |
| No change of the runtime, no interface for stores | brief, boundary | no library module in the diff |
| Axioms `propext`, `Quot.sound` at most | L13 | `#print axioms` in the tests, `scripts/classical-free/REP10.txt` |
