# Task brief: KiCS2-for-Lean prototype, step 2d (removing the conditions on exhaustiveness)

14 December 2026 · Timothy Barbour

## Goal and scope

Step 2c proved the exhaustiveness theorem E per exhaustive round, but under three conditions (`doc/reports/REPORT-2c.md` section 1.3, `doc/REVIEW-2C-3X.md` sections 2.3–2.6). The first two are the hypotheses `MergeSpec` and `Good`; the third is that E is stated per round rather than for the list the iterative search reports. This step removes them. In order:

1. Make the scope tests tell their failure causes apart, and add differential tests from well-scoped maps.
2. Prove the merge case of unification, so `MergeSpec` stops being a hypothesis.
3. Prove that the `N.L` and `Bool.L` unifiers emit well-scoped bindings (G9).
4. Prove that the lifted functions preserve goodness, so `Good` is discharged for programs built from them.
5. Make the public iterative search take a refining program, and prove E for the list it reports.

Proofs are required on `N.L` and `Bool.L` only, as in step 2c.

Everything stays hand-written: no macros, no elaborators, no `MetaM`. Two tasks run in parallel:
- `doc/TASK-3y.md` works in a new `Cleap/` library;
- `doc/TASK-T2.md` adds new files under `KicsLean/`.

Don't touch `Experiments/`, `Cleap/`, or the files T2 adds. T2 depends on `N.L.Good`, `Bool.L.Good`, `Scoped`, `narrow_good`, `sem` and `ApproxOrder`: don't rename them or change their statements, though you may add lemmas. In `KicsLean.lean`, insert any new imports before `KicsLean.Tests`; T2 appends after it. Keep edits to `lakefile.toml`, `KicsLean.lean` and `doc/CHECKS.md` small, so that merging the three steps stays trivial.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it.

**If time runs out, stop in the order above.** Each part is useful without the later ones. Report exactly what is proved, under which hypotheses, and what is missing.

## Inputs

- **Design:** `doc/DESIGN.md`. Relevant sections: Meaning (soundness, exhaustiveness), Lifted types (well-scoped maps, good programs, the specification), Strictness and termination (consequences of fuel), Search. Relevant decisions: D10, D12, D22, D23.
- **Earlier work:**
  - `doc/reports/REPORT-2c.md`, especially 1.3, findings 4–6 and section 6;
  - `doc/REVIEW-2C-3X.md` sections 2.3–2.6;
  - the code in `KicsLean/`.
- **Lean:** 4.25.0, core only. `lake build --wfail`, `lake test`, `scripts/check-forbidden.sh` and `scripts/test-checks.sh` must keep passing.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| H1 | Test result for binding lists | `inductive BindingTestResult \| illScoped (at : Nat) \| inconsistent (at : Nat) \| success (D : DecisionMap)`. A list is run one binding at a time. Before each binding, check that it satisfies `BindOK` in the current map: `Reach []` for its key and any alias target, decided with `reachB`. If not, the result is `illScoped`. If adding the binding fails, the result is `inconsistent`. The run stops at the first of either. The old comparison of success patterns is replaced (REVIEW-2C-3X 2.4). |
| H2 | What G9 means for a unifier | `N.L.Good Γ a → N.L.Good Γ b → Bool.L.Good Γ (unify s a b)`, and likewise at `Bool.L`. `unify` pull-tabs, so its guards sit under scopes extended by the choices in `a` and `b`, not under `Γ` itself. Prove it through a lemma on `unifyK` generalised over the accumulated bindings and the continuation. Each guard's list must be well-scoped whether or not adding it succeeds: `BindsWS'` constrains later bindings only once the earlier ones have been added. G1 and G2 below are therefore the `unify` case of P1. |
| H3 | Goodness of lifted functions | For each of `not.L`, `add.L`, `double.L`, `half.L`, `isZeroSum.L`, `ensure.L` (at `N.L` and `Bool.L`) and `unify` (at `N.L` and `Bool.L`), every fuel and every supply: good arguments give a good result. A `Good` proof for a program built from these is then by composition. A lemma that fails as stated is a finding. Report it, and state the weakest form that holds. |
| H4 | Public search interface | Multi-round iterative search is offered only as `Refining.search`, which takes a `Refining` program, that is, one with its refinement proof. The unrestricted multi-round `search` is removed, or renamed and documented as unsound for deduplication, and kept only for the tests that record why. `searchAt` (one round, any program) stays as the debugging interface. Tests that used `search` move to `Refining.search` with a proof, or to `searchAt`. `Bench.lean` may be edited. Keep the all-rounds function under a new name, such as `searchAllRounds`, so that `Refining.search_eq` and the measurements M1 and M3 survive. |
| H5 | E for the accumulated list | Prove the chain of REVIEW-2C-3X 2.6. (1) On well-scoped maps, `sameAs` implies equal lookup behaviour. (2) Equivalent maps give equal evaluation results. (3) Refinement preserves an earlier reported answer. (4) Suppressing a later answer with a `sameAs` map preserves coverage. E2 assumes, like `theoremE`, that the program is good at fuel `m` (`Completes.Good`) and `LawfulProbe`, at `N.L` and `Bool.L`; D1 needs well-scoped answer maps, which W3 gives for good programs. Then state E over `Refining.search`'s result: if it reports exhaustive, every coherent `σ` and `v` with `sem σ (P m s₀) = value v`, at any fuel `m` at or above the last round's, are covered by a reported `(a, D)` with `σ ⊨ D` and `v = a[σ]`. If (1) or (2) is false as stated, report the counterexample and change the filter instead (for example, compare canonical forms). |
| H6 | Differential tests (optional; after part 5 if time is short) | A small generator of well-scoped maps and binding lists, deterministic and fuel-bounded (no randomness at build time), with at least a few hundred cases. Each case is checked against the valuation oracle: when the result is `success D'`, then for each valuation in a finite family, `σ ⊨ D'` exactly when `σ ⊨ D` and `σ` satisfies the bindings; when it is `inconsistent`, no valuation in the family satisfies both. The family must contain a witness for every case that should succeed. Use the reference unifier where it applies. |

## Theorems

All without `sorry`. Axioms at most `propext`, `Quot.sound` and `Classical.choice`. A theorem this brief lets you leave "stated" is a `def … : Prop`, used as an explicit hypothesis where later theorems need it. Every 2c theorem must keep holding; where a hypothesis is discharged here, restate it without that hypothesis and keep the old form only if something still needs it.

| Id | Statement | Requirement |
| --- | --- | --- |
| M1 | `MergeSpec`: the merge step satisfies `StepSpec` for well-scoped maps and reachable `i`, `j` with distinct decided canonical IDs. Suggested route: induction on the compressed rank, with the merged argument entries forming an evolving map (REPORT-2c 1.3). | Required |
| M2 | W1, U1, U2 for binding lists, with no `MergeSpec` hypothesis | Required, from M1 |
| G1 | H2 for the `N.L` unifier (`unifyK` with `bindK`, `unifyZero`, `unifySucc`) | Required |
| G2 | H2 for the `Bool.L` unifier | Required |
| P1 | H3 for every listed function | Required for `not.L`, `add.L`, `ensure.L` and `unify`. `half.L`, `double.L` and `isZeroSum.L` are optional: they may be stated, and each one proved removes one hypothesis. |
| P2 | `Good` proved for at least the programs of tests T1–T4 and U1–U9 at every fuel, by composing P1 | Required for those that P1 covers |
| C2 | C1, W3, S3 and E with no `MergeSpec` hypothesis, and with `Good` discharged for the programs in P2 | Required, from M1–P2 |
| D1–D4 | The four steps of H5 | Required |
| E2 | E for `Refining.search`'s accumulated list (H5) | Required, from D1–D4 |

## Tests

As `#guard`s in `Tests.lean`, or in a new test module if it grows too large. All existing tests must give the same answers and flags. Move those that used the unrestricted `search` as H4 says.

| Test | Check | Expected |
| --- | --- | --- |
| B1 | H1 on every equation of the U11 families, including unsatisfiable ones | never `illScoped` |
| B2 | H1 on the three ill-scoped binding sequences of W4 and on U12's negative cases | `illScoped` at the right position |
| B3 | H1 on an inconsistent but well-scoped list, such as `x := 0` then `x := 1` | `inconsistent` at position 1 |
| B4 | A merge: two decided variables with decided arguments, aliased. Include a merge that must fail at depth 2 and one that succeeds and aliases nested argument holes. | as the oracle says |
| R1 | H6 | every case agrees with the oracle |
| R2 | A non-refining program that returns `zero` at fuel 1 and `succ zero` at fuel 2 under the empty map (REVIEW-2C-3X 2.6) | the renamed all-rounds search drops `succ zero` (pinned, as the record of why); `searchAt` at fuel 2 gives it |

## Acceptance criteria

- [ ] `lake build --wfail` succeeds; all tests pass as part of the build.
- [ ] No `sorry`, `partial`, `unsafe`, `implemented_by`, `partial_fixpoint` or `@[extern]`. Audit R6–R8 pass.
- [ ] M1, M2, G1, G2 are proved. `MergeSpec` no longer appears as a hypothesis of any final theorem.
- [ ] P1 is proved for at least `not.L`, `add.L`, `ensure.L` and `unify`, and P2 for the programs it covers.
- [ ] The public iterative search requires a refining program (H4); E2 is proved.
- [ ] B1–B4 and R2 pass; R1 if H6 was done.
- [ ] `doc/reports/REPORT-2d.md` is written.

## Out of scope

- Metaprogramming and generated proofs (steps 3y and 3i).
- The tier 2 combinator (T2).
- New proofs for `List.L`, `Pair.L` and `Color.L`, beyond keeping them building.
- Types without a nullary constructor (Q15, REVIEW-2C-3X 2.5): note in the report what the model construction would need, but don't change it.
- Theories, `BranchView`, CHR; performance work.

## What to report back

Write `doc/reports/REPORT-2d.md` with:

1. **Status:** each acceptance criterion, met or not. For each theorem: proved, proved under which hypotheses, stated, or missing.
2. **Design findings:** anything in `doc/DESIGN.md` or H1–H6 that proved wrong, unworkable or underspecified, with the evidence. This matters most. In particular, report whether goodness is compositional as the design claims, and whether the `sameAs` filter needed changing.
3. **Choices made:** every decision this brief didn't fix, and why.
4. **Proofs:** size and difficulty of each, and any definition that changed to become provable.
5. **Recommendations for step 3i:** the exact per-type and per-function lemmas the generator must emit so that a generated program's `Good` proof and refinement proof are mechanical.

Don't edit `doc/DESIGN.md`; put proposed changes in the report.
