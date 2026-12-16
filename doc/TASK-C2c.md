# Task brief: step C2c (capsules that can't reveal counts, and a count gate on the source)

16 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-55-61.md` ("#58–59 — two limits to the count restriction"), `doc/reports/REPORT-C2.md`, and `doc/DESIGN.md` D24, D33, Q22, L18, L23

## Goal and scope

Step C2's theorems about membership, emptiness, counts and stability stand. Two things about its interface don't do what D33 says. Both were checked by running `main` at `3288516`:

```lean
def visibleSize {β : Type} (b : KicsLean.Bag β) : Nat :=
  Quotient.lift (fun xs : List β => xs.length) (fun _ _ h => List.Perm.length_eq h) b
-- on the bag of `capsule zero1.R 4`: 1.  On `capsule zero2.R 4`: 2.
-- `zero1` fails the count gate, and its multiplicity is still readable.

@[logic] def boolZero : N :=
  let b : Bool := free
  match b with
  | true => N.zero
  | false => N.zero
-- boolZero.L lvl s = M1.L lvl (fun _ => zero) (fun _ => zero) (hole …): two answers.
-- `Bool.L.narrow i (fun _ => N.L.zero)` satisfies `N.L.NoVar` (proved): no hole or guard is left.
```

1. **The set-level result reveals counts.** `Bag` is lists up to permutation, and length respects permutation.
2. **The gate looks at the evaluated term.** Narrowing turns a data hole into an ordinary-looking choice, so a program with a variable can pass.

Parts, in stop order:

- **C2c.0** Pin both examples as regressions.
- **C2c.1** A set-level result type that hides counts, with the counted bag behind it.
- **C2c.2** A count gate that rests on the source.
- **C2c.3** (Optional) The provenance invariant, on one hand-built example.

Two tasks run in parallel:
- `doc/TASK-S3.md` edits `Cleap/Source/`, `Cleap/Bridge/`, `Cleap/Meta/Capability.lean`;
- `doc/TASK-C3a.md` changes `Constraint.atom` in `KicsLean/Core.lean` and adds search modules.

You may edit `KicsLean/Capsule.lean`, `KicsLean/CapsuleCount.lean`, their tests, and add one module under `Cleap/Meta/` for the gate, with its environment extension. Don't edit `Cleap/Meta/Capability.lean` or `Cleap/Meta/Lift.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Inputs

- **Design:** `doc/DESIGN.md` D24, D33, Q22.
- **Review:** `doc/REVIEW-55-61.md`, the section on #58–59.
- **Code:** `KicsLean/Capsule.lean` (`Bag`, `Capsule`, `capsule`, `capsule_mem_iff`, `capsule_decided_agree`), `KicsLean/CapsuleCount.lean` (`CountedBag`, `VarFree`, `capsuleCounted`, `capsuleCounted_stable`, `forget_capsuleCounted`), `KicsLean/Sorts.lean` (`Site.data`, `Site.branch`), the tests `Cleap/Tests/Capsule.lean` and `CapsuleCount.lean`.
- **Lean:** 4.25.0, core only. Every check of `doc/CHECKS.md` must pass. Axioms at most `propext` and `Quot.sound`, pinned.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| M1 | The ordinary result | A set: lists up to having the same members. `capsule` returns it. Its operations are membership, emptiness, and eliminators that respect the quotient, such as existential and universal tests. No operation on it distinguishes `[0]` from `[0, 0]`, because they are equal there. |
| M2 | The counted result | The permutation quotient stays, as the carrier of `CountedBag` only, built from an internal ground list on the eligible path. `forget : CountedBag β → MemSet β` maps one quotient to the other. |
| M3 | The gate (what it means) | "No variables" is a property of the source: no `free` in the query's definition or in any tier 1 logic definition it calls, transitively, used or not. An unused `free` is refused. This is the literal reading of the accepted review; the source trace semantics of Q22 may later relax it. |
| M4 | The gate (how it is checked, for now) | The generator's metaprogram checks M3 on the skeleton and records the result in an environment extension. `capsuleCounted` is reached through an elaborator or command that refuses a query without the record. This trusts the metaprogram, so say so: the capability is reported as checked by the generator, not proved. |
| M5 | The gate (preferred design, L23) | A kernel-checked provenance invariant: every choice ID in the run is a program choice site of the program's sort context (`Site.branch`), none a data hole (`Site.data`). It needs a sort context for generated programs, which step P1 provides. M4 is the interim form; its removal is triggered by P1. C2c.3 tries the invariant on one hand-built typed program. |
| M6 | `VarFree` | Kept as a necessary condition and renamed to say what it is (no hole or guard in the evaluated term). It no longer opens the gate by itself. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| Q1 | `MemSet.ofList [0] = MemSet.ofList [0, 0]`, and in general equality iff same members | Required |
| Q2 | `capsule_mem_iff`, `capsule_isEmpty_iff`, `capsule_decided_agree` and the undecided theorems, restated over `MemSet` | Required |
| Q3 | `forget` commutes with evaluation: `forget (capsuleCounted …) = capsule …` at the same fuel and budget | Required |
| Q4 | `capsuleCounted_stable` and the count laws still hold | Required |
| G1 | The target-level counterexample: `N.L.NoVar (Bool.L.narrow i (fun _ => N.L.zero))` | Required, as a pinned theorem |
| G2 | (C2c.3) For one hand-built typed program without data sites, the provenance invariant holds and implies the old term-level condition; for the `boolZero` shape it fails | Optional |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| R1 | `visibleSize` applied to the result of `capsule` | no longer type-checks; the error is pinned |
| R2 | The capsules of `zero1` and `zero2` | equal as set-level results (both decide `{0}`); their counted forms differ, and `zero1` has none |
| R3 | `boolZero` at the count gate | refused, with a message naming the `free` |
| R4 | A query with an unused `free` | refused (M3) |
| R5 | A query whose tier 1 callee contains `free` | refused |
| R6 | The five rows of `doc/REVIEW-39-53.md` §5 and step C2's extra cases | counts unchanged: 1, 2, 1, 2, 4 |
| R7 | Step C4's `rows_parallel` | unchanged |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] C2c.0 and C2c.1: Q1–Q4, R1, R2, R6, R7.
- [ ] C2c.2: G1, R3–R5; the capability report shows the gate as checked by the generator.
- [ ] `doc/TRACE.md` gains section 30. `doc/reports/REPORT-C2.md` gains a section for this step.

## Out of scope

- Capsules over constrained computations, outer links and projection (Q8).
- Counts beyond the no-variable case, and any source trace semantics (Q22).
- Capsules over parallel rounds across fuel.

## What to report back

Add to `doc/reports/REPORT-C2.md`: the status of each criterion and theorem; **design findings** against D24, D33 and M1–M6, with evidence (this matters most), in particular which eliminators a client of the set-level result actually needs, and whether the provenance invariant looks provable for generated programs once P1 lands; choices this brief didn't fix. Don't edit `doc/DESIGN.md`; put proposed changes in the report.
