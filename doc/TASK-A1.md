# Task brief: step A1 (audit and constructivity)

15 December 2026 · Drafted by Claude for Timothy Barbour, with design advice from Fable · Follows `doc/ADOPTION.md` A1 and `doc/REVIEW-24-36.md` §4

## Goal and scope

Make every verified claim's assumptions visible, with nothing hidden by how or where a declaration is registered (L20, D29). Then start shrinking the classical dependencies of the runtime proofs toward L13's target of `propext` and `Quot.sound` only. In order:

1. **Split the generated-code audit into three checks.** Each check gets fixtures that it must reject.
2. **Pin the current dependency profile.** Record a named, decreasing list of exceptions, and fail CI on any new unapproved dependency.
3. **Remove `Classical.choice` from the four known roots,** and report how many runtime theorems are freed.
4. **Enforce the development rule** against direct classical principles in migrated modules.

Two tasks run in parallel:
- `doc/TASK-R1.md` adds new files only;
- `doc/TASK-S1.md` adds `Cleap/Source/`.

You may edit:
- `Cleap/Meta/Audit.lean`, `Cleap/Meta/Ext.lean`, `Cleap/Tests/Audit.lean` and `Cleap/Tests/AuditSelfTest.lean`;
- `Audit/` and `AuditFixtures/`;
- `scripts/` and the CI workflow;
- `doc/CHECKS.md`;
- `KicsLean/Unification.lean`, `KicsLean/Proofs.lean`, and any other `KicsLean/` module needed to remove a classical root.

Don't change any theorem's statement. A proof may change, and a new lemma may be added. If R1 or S1 lands first, re-run your inventory on their files. If R1 lands first, add its test modules to `Cleap/Tests/Audit.lean` and update the pinned counts. S1's library `CleapSource` is outside the generated-code audit.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Inputs

- **Design:** `doc/DESIGN.md`.
  - Sections: Evidence, assumptions and capabilities; Lifting existing definitions (tier 2 calls).
  - Requirements and decisions: L9, L13, L20, D29, D31.
- **Plan:** `doc/ADOPTION.md` A1, whose fixtures this brief adopts; `doc/ARCHITECTURE.md` §6.
- **Earlier work:**
  - `doc/CHECKS.md`;
  - `doc/reports/REPORT-3i.md` finding 5 (rigid callees as audit boundaries);
  - `Cleap/Meta/Audit.lean` (`collectAxiomsUpTo`, `rigidCalleeExt`);
  - `Audit/Main.lean` (the runtime audit, rules R1–R8).
- **Measured by Fable on `fce7d5f`:** 103 of 1,140 theorems in `KicsLean` depend transitively on `Classical.choice`. At least four name a classical principle directly: `step_spec`, `aliasSpec`, `wellScoped_add_alias` and `bfs_eq`. The first three are the rank construction over `Dep`, which is decidable on a finite map. `bfs_eq` is probably a case split on a decidable flag. The test used a fixed list of constants, so treat four as a lower bound.
- **Lean:** 4.25.0, core only. Every existing check must keep passing, adapted where this step changes it.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| V1 | The three checks | **Structural:** every generated definition is structural, with no `WellFounded.fix` (rule G2 as now). **Computation:** generated definitions use no axioms, and the walk stops at a declared rigid callee **only for this check**. **Dependency report:** a transitive walk over every recorded declaration and every pinned theorem, with no boundary at all. It traverses rigid callees, helpers, instances and proof bundles, and records the path to each axiom found. |
| V2 | What may stop a walk | Only check 2 stops, and only at a callee recorded **for the declaration being audited**, never at a name that some other declaration registered. Registration order and imports can't change any verdict. |
| V3 | Profiles | Three permitted profiles: *none* (generated computation); *propext + Quot.sound* (L13's target for proofs); *propext + Quot.sound + Classical.choice*, allowed only for a declaration on the exception list. A theorem's profile is computed, never declared. |
| V4 | The exception list | A file such as `doc/AXIOM-EXCEPTIONS.md`, or a Lean list checked by the audit. Each entry has the declaration, the root that brings in choice, a reason, and the next step. The audit fails if a declaration not on the list needs choice, and warns if a listed one no longer does, so the list only shrinks. Start with the current 103 in `KicsLean`, plus whatever the inventory finds in `Cleap` and the generated proofs, grouped by root. |
| V5 | Removing a root | Prefer an explicit witness, a proved decision procedure, or induction over finite structure. For `Dep` under `WellScoped`, a decision procedure with a soundness and completeness proof. A bounded occurs check may replace a propositional test only with an adequacy proof at its fuel limit. Don't weaken any statement. |
| V6 | The development rule | In modules marked migrated, which starts with those freed in part 3, `scripts/check-forbidden.sh` rejects `open Classical`, `classical`, `Classical.byCases`, `Classical.em`, and `Classical.choice`. The resolved dependency check of V1 is the authority; this text check only catches mistakes early. Negative fixtures live outside production modules. |

## Work

### A1.1 Three checks

Implement V1 and V2, and replace the present single walk. Fixtures, following `doc/ADOPTION.md` A1:

| Fixture | Expected |
| --- | --- |
| F1 An axiom-free structural definition | Passes all three checks at profile *none* |
| F2 A rigid wrapper around `Nat.gcd` | Check 2 passes. Check 3 reports `propext` through `Nat.gcd`, with its path. Its recursion form doesn't fail check 1. |
| F3 A disallowed axiom (a local `axiom` in a fixture) behind a rigid wrapper, reached through an indirect helper and a proof that uses the wrapper | Check 3 fails, with the path. Audit again after registering an unrelated call to the same name elsewhere: still fails. |
| F4 A computational result that uses a noncomputable decider | Fails the executable requirement. A proof-only use of the same decider is classified as logical, not computational. |
| F5 A theorem that uses `Classical.choice` and isn't on the list | Fails, naming the root |

### A1.2 Pinned profile

Run check 3 over every theorem in `KicsLean`, `Cleap` and the generated proofs. Write the exception list (V4). Pin the profiles of the headline theorems in a test:
- `theoremE`, `Refining.search_complete` and `mergeSpec`;
- step 3i's `answers_iff`, `search_exact` and `search_has_instance`;
- `toRef_add`;
- the T2 theorems.

Make CI fail on a new unapproved dependency.

### A1.3 Remove the roots

Free `wellScoped_add_alias`, `aliasSpec` and `step_spec` with a decision procedure for `Dep` (V5), and `bfs_eq` with a decidable case split. Find any further direct roots that the fixed-list test missed, and free those that are cheap. Report the count of choice-dependent theorems before and after, and update the list.

### A1.4 Rule

Mark the freed modules as migrated, and enforce V6 in them.

## Acceptance criteria

- [ ] `lake build --wfail` succeeds; all checks pass, with the audit's three parts in place of the old walk.
- [ ] F1–F5 behave as specified. F3 fails before and after the unrelated registration.
- [ ] The exception list exists, CI enforces it, and it is smaller at the end than at the start.
- [ ] The four named roots no longer use `Classical.choice`, or each remaining one is explained with the obstacle.
- [ ] No theorem statement changed.
- [ ] `doc/CHECKS.md` describes the three checks, the profiles and the list. `doc/TRACE.md` gains section 14 for A1 naming L13 and L20.
- [ ] `doc/reports/REPORT-A1.md` is written.

## Out of scope

- New verified claims; R1's and S1's theorems.
- Constructivity of Lean core or of rigid callees: report it, don't change it.
- Capability reporting per query (step E1).
- Emitting the closed specialisation for rigid calls (the target of D31): note what the audit would need from it.

## What to report back

Write `doc/reports/REPORT-A1.md` with:

1. **Status:** each criterion; the before and after counts.
2. **Design findings:** anything in D29, V1–V6 or L13 that proved wrong or unworkable, with the evidence. This matters most. In particular, report whether the proof profile *propext + Quot.sound* is reachable for the runtime at reasonable cost.
3. **The remaining exceptions,** grouped by root, with an estimate per root.
4. **Choices made** that this brief didn't fix.
5. **Recommendations** for step E1's capability report, which will consume these profiles.

Don't edit `doc/DESIGN.md`; put proposed changes in the report.
