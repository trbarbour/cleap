# Build and CI checks

How the KicsLean package is built and which automated checks guard it, each traced to the requirement that needs it. Requirements are from `doc/DESIGN.md` (L1–L12, D1–D27) and `doc/TASK.md` (acceptance criteria, "AC").

## Package

| Item | Choice | Traces to |
| --- | --- | --- |
| Toolchain | `lean-toolchain` pins `leanprover/lean4:v4.25.0` | TASK "Inputs and environment" |
| Dependencies | None; Lean core only | TASK "Inputs and environment" |
| Library `KicsLean` | Modules `Core`, `Lifted`, `Order`, `Search`, `Meaning`, `WellScoped`, `Agreement`, `Invariants`, `Unification`, `Reference`, `Proofs`, `Completeness`, `Tests` (`Order` and `Reference` added in step 2b, TASK-2.md; `Meaning`, `WellScoped`, `Agreement`, `Invariants`, `Unification` and `Completeness` in step 2c, TASK-2c.md); the root module imports all of them, so `lake build` runs the `#guard` tests | TASK "Layout", AC 1 |
| Modules `Equality`, `EqualityTests` | Review follow-up (REVIEW-3Y-2D-T2 §4.2): `=:=` decides equality of its operands for `N.L` and `Bool.L`, with differential tests on generated operand pairs; imported by the root module | D10, D22 |
| Modules `SearchSound`, `SemLemmas`, `Transport`, `ReferenceMilestone` | Step 3i part I0 (`doc/TASK-3i.md`): soundness of the list `Refining.search` reports, valuation adequacy of `add`, `ensure`, `=:=` and `narrow`, transport through a reference isomorphism (J1), and the milestone T1, T3, T4 proved for the hand-written query `x + y =:= 2 &> x`, whose search result the kernel computes (`decide +kernel`); imported by the root module | L4, D12, D23, Q12 |
| Module `MonoGeneric` | Step 3i part I3: monotonicity of `ensure` at any target with `MonoTarget`, and `LawfulProbe` by transport for a native order; imported by the root module | L3, D22 |
| Modules `Rigid`, `RigidProofs`, `RigidTests` | Step T2 (`doc/TASK-T2.md`): the tier 2 rigid lift, theorems A1–A6 and tests K1–K10, imported last by the root module; `KicsLean.Rigid` is in the audit's default axiom-free list, so R8 covers it as it covers `Core` and `Lifted` | TASK-T2 "Acceptance criteria", L8, D20 |
| Executable `bench` | Root `Bench.lean`, for M1 and M2 | TASK "Layout", "Measurements" |
| Executable `audit` | Root `Audit/Main.lean`; Lake's `testDriver`, so `lake test` runs it | C3 below |
| Library `AuditFixtures` | Deliberately bad declarations; not a default target | C4 below |
| Library `Experiments` | Step 3 experiments (`doc/TASK-3x.md`): prelude, metaprograms in `Experiments/Meta/`, tests per experiment, `Experiments/Audit.lean`; a default target, so `lake build` runs its tests | TASK-3x "Layout", acceptance 1 |
| Library `Cleap` | Step 3y (`doc/TASK-3y.md`): `Cleap/Prelude.lean`, `Cleap/Placeholders.lean`, the generator in `Cleap/Meta/`, tests in `Cleap/Tests/`; a default target | TASK-3y "Inputs and layout" |
| Library `CleapTests` | Root `CleapTests.lean`: the generated-declaration audit and its self-test; a default target | TASK-3y acceptance 7 |
| Library `CleapCompat` | Roots `CleapCompat.With` and `CleapCompat.Without`: the same ordinary module with and without `import Cleap`; a default target | TASK-3y S3, L1 |
| Options | `autoImplicit = false`, `relaxedAutoImplicit = false` | Compile-time error detection: a misspelt variable is an error, not a new implicit argument |

## Checks

CI (`.github/workflows/ci.yml`) runs these on every push to `main` and every pull request. Each can be run locally with the same command.

| # | Check | Command | Fails on | Traces to |
| --- | --- | --- | --- | --- |
| C1 | Text check of the sources | `scripts/check-forbidden.sh` | The words `sorry`, `admit`, `partial`, `unsafe`, `implemented_by`, `partial_fixpoint`, `extern`, `native_decide`, `termination_by`, `decreasing_by` anywhere in `KicsLean*.lean`, `Bench*.lean`, `Experiments*.lean`, `Cleap.lean`, `Cleap/*.lean`, `CleapTests.lean` or `CleapCompat/*.lean`, comments included, except the metaprogram files listed by name in the script (every listed file must exist) | AC 2 ("checked with grep"), AC 3, L3, L9; TASK-3x Rules |
| C2 | Strict build | `lake build --wfail` | Any error or warning, including "declaration uses `sorry`" and a failing `#guard` | AC 1, L9 |
| C3 | Semantic audit | `lake test` (= `lake exe audit`) | Rules R1–R8 below, on every declaration in modules under `KicsLean`, `Bench` and `Cleap.Prelude` | AC 2, AC 3, AC 4, L3, L9 |
| C4 | Self-test of C1 and C3 | `scripts/test-checks.sh` | C1 accepting `AuditFixtures/Bad.lean` or an exempt metaprogram named explicitly, C6 accepting two modules that differ, or C3's report on the fixtures differing from `AuditFixtures/expected-audit.txt` | Guards C1, C3 and C6 against passing vacuously |
| C5 | Audit of generated declarations | part of C2: `Experiments/Audit.lean` and `Cleap/Tests/Audit.lean` run `#audit_generated` | Any declaration a generator recorded that is not a plain definition (G1), reaches `WellFounded.fix`, `WellFounded.fixF` or `Lean.Order.fix` through the package's declarations (G2), or depends on any axiom (G3); also an empty record, and a change in the pinned count. `Experiments/AuditSelfTest.lean` and `Cleap/Tests/AuditSelfTest.lean` check that it rejects well-founded recursion and an axiom. **Rule P** (step 3i, J7) for generated theorems and bundles, recorded separately (`generatedProofExt`): a definition or theorem, structural (G2), and no axiom beyond `propext`, `Quot.sound`, `Classical.choice`; both counts pinned; `#audit_proofs` in `Cleap/Tests/AuditSelfTest.lean` checks that it rejects `Lean.trustCompiler`. **Rigid callees** (step 3i, I7): the G2 and G3 walks stop at a function that generated code calls rigidly (`rigidCalleeExt`), since it is user code run unchanged (`Nat.gcd` uses `propext`) | TASK-3x Rules and acceptance 3; TASK-3y acceptance 7; TASK-3i J7 |
| C6 | Import-only compatibility | `scripts/check-compat.sh` | `CleapCompat/With.lean` and `CleapCompat/Without.lean` differing below their first line (the import); C2 builds both, and their pinned `#print` output makes any change in meaning a build failure | TASK-3y S3, L1 |
| CS1 | Source semantics stays independent | `scripts/check-source-deps.sh`; self-test `--self-test`, run last by `scripts/test-checks.sh` | A module under `Cleap/Source/` (library `CleapSource`, step S1) importing anything but `Init`, `Std`, `Lean` or an existing `Cleap.Source` module; imports are read by Lean's own header parser (`lean --deps-json`), so every import form Lean accepts is seen; the self-test fails if the fixtures `scripts/fixtures/source-deps-bad` and `source-deps-split` (import `KicsLean.Core`, the second with the name on the line after `import`) are not rejected for that import (D1) or the real tree is rejected (D2). Its axioms are pinned in `Cleap/Source/Axioms.lean` (D3, part of C2). Numbered `CS1`, not `C7`, so as not to collide with the audit checks of step A1 | TASK-S1 Rules, D1–D3, L15, D34 |

### Audit rules (C3)

| Rule | Rejects | Traces to |
| --- | --- | --- |
| R1 | `unsafe` declarations | L9, AC 2 |
| R2 | `partial def` (an `opaque` with an `_unsafe_rec` companion) and any other partial declaration | L3, AC 2 |
| R3 | `@[implemented_by]` | L9, AC 2 |
| R4 | `@[extern]` | AC 2 |
| R5 | Axioms declared by the package | L9 |
| R6 | Definitions using `WellFounded.fix` or `Lean.Order.fix` (well-founded recursion, `partial_fixpoint`) | L3, D3, AC 3 |
| R7 | Dependence on any axiom other than `propext`, `Quot.sound`, `Classical.choice`; this catches `sorryAx` and `native_decide`'s `Lean.ofReduceBool` | AC 4 |
| R8 | Any axiom at all in a non-theorem declaration of `KicsLean.Core` or `KicsLean.Lifted` | AC 3 ("`#print axioms` reports no axioms for any lifted definition") |

The audit fails if it finds no declarations at all, so a wrong module list cannot pass vacuously.

## Design choices

**Text check and semantic audit, not one or the other.** TASK.md asks for a `grep`, which is simple and catches the keywords wherever they appear, but it can't see a `sorry` introduced by a tactic or macro, an axiom reached through a helper, or well-founded recursion that Lean chose without `termination_by`. The audit inspects what the kernel received and catches those, but it can't see source-level intent such as a comment. Each covers the other's gaps, so both run.

**Own audit tool rather than `lean-action`'s `axiom-audit` option.** The upstream option audits only the package's root namespace, while the lifted types are named `N.L`, `Bool.L` and so on, outside any `KicsLean` namespace. Its README warns it needs a recent enough Lean, untested here on 4.25, and it checks axioms only. The local tool selects declarations by module, which matches the layout, and also enforces R1–R6 and R8.

**Warnings as errors (`--wfail`).** Lean reports `sorry` only as a warning. Making every warning fatal catches it at build time and keeps the build clean of linter warnings too. If a specific linter proves noisy, it can be turned off by name in `lakefile.toml` rather than dropping `--wfail`.

**Golden-file self-test.** The fixtures' expected report is stored verbatim, so any change in what the audit reports, including a rule that stops firing, fails CI. The file is tied to Lean 4.25.0's auxiliary names (for example `_proof_1_1`) and must be regenerated when the toolchain changes: `lake exe audit --axiom-free AuditFixtures.AxiomFree AuditFixtures 2> AuditFixtures/expected-audit.txt`.

## Not yet covered

- Kernel replay with `leanchecker`: bundled only from Lean 4.28; on 4.25 it would mean building the external `lean4checker`. Worth adding if the toolchain moves.
- "Every lifted definition is structural" is enforced by R6 for all definitions in the package. Search (B14) and the bench are expected to be structural too, so this is not narrowed to the lifted modules.
