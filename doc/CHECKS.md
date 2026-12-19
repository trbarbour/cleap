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
| Modules `Sorts`, `SortedModel`, `SortedSearch`, `SortedTests`, `Products`, `ProductQueries` | Step R2 (`doc/TASK-R2.md`): the type-code signature (`TypeCode`), compatibility of a typing context with a decision map and its preservation, the joint well-typed model, the instance theorem over compatible states, completeness for tuple products and the joint-answer queries; imported by the root module and listed in `scripts/check-classical.sh` (C7) | L14, L17, D28, D30 |
| Module `SplitComplete` | Step P5 (`doc/TASK-P5.md`): the split interface of a complete search (`Simulates`; the typed half, a class `TypedInstance` until step P6 retired it for the lemma `wellTyped_instance`) with scalar instances and the search theorems over it; since step P6 imported by `Branch`, whose `BranchTerm` assumes `Simulates`; imported by the root module and listed in `scripts/check-classical.sh` | Q24, L17, D39 |
| Executable `bench` | Root `Bench.lean`, for M1 and M2 | TASK "Layout", "Measurements" |
| Executable `audit` | Root `Audit/Main.lean`; Lake's `testDriver`, so `lake test` runs it. It imports `Cleap.Meta.Audit` (the shared walks) and reads the generators' records from the environment | C3 below |
| Library `AuditData` | `Audit/Exceptions.lean` (the type `ExceptionGroup`) and `Audit/ExceptionData.lean` (the exception list for `Classical.choice`, empty since step A1); imported by the `audit` executable | R9 below; TASK-A1 V4 |
| Library `AuditFixtures` | Deliberately bad declarations; not a default target | C4 below |
| Library `Experiments` | Step 3 experiments (`doc/TASK-3x.md`): prelude, metaprograms in `Experiments/Meta/`, tests per experiment, `Experiments/Audit.lean`; a default target, so `lake build` runs its tests | TASK-3x "Layout", acceptance 1 |
| Library `Cleap` | Step 3y (`doc/TASK-3y.md`): `Cleap/Prelude.lean`, `Cleap/Placeholders.lean`, the generator in `Cleap/Meta/`, tests in `Cleap/Tests/`; a default target. Step P2 (`doc/TASK-P2.md`): `Cleap/Std/`, the one owner of a lift of a type defined outside Cleap's clients (`Cleap.Std.Prod`). Step P5: the owner's instances (`Cleap.Std.ProdInst`), imported by the root since the generator fix of `doc/reports/REPORT-P5.md` F5. Step P6 (`doc/TASK-P6.md` J8): `Cleap.Std.Prod` is the owner's public module, exporting the lift (`Cleap.Std.ProdCore`, internal, where `Prod` is derived) with the instances | TASK-3y "Inputs and layout"; TASK-P2 O1 |
| Library `CleapTests` | Root `CleapTests.lean`: the generated-declaration audit and its self-test; a default target | TASK-3y acceptance 7 |
| Library `CleapCompat` | Roots `CleapCompat.With` and `CleapCompat.Without`: the same ordinary module with and without `import Cleap`; a default target | TASK-3y S3, L1 |
| Options | `autoImplicit = false`, `relaxedAutoImplicit = false` | Compile-time error detection: a misspelt variable is an error, not a new implicit argument |

## Checks

CI (`.github/workflows/ci.yml`) runs these on every push to `main` and every pull request that changes more than documentation. A pull request that changes only `doc/**` or Markdown files is skipped (`paths-ignore`): no check reads those files, so its result would be main's; such a pull request merges on review alone (Tim, 17 December). Each check can be run locally with the same command.

| # | Check | Command | Fails on | Traces to |
| --- | --- | --- | --- | --- |
| C1 | Text check of the sources | `scripts/check-forbidden.sh` | The words `sorry`, `admit`, `partial`, `unsafe`, `implemented_by`, `partial_fixpoint`, `extern`, `native_decide`, `termination_by`, `decreasing_by` anywhere in `KicsLean*.lean`, `Bench*.lean`, `Experiments*.lean`, `Cleap.lean`, `Cleap/*.lean`, `CleapTests.lean` or `CleapCompat/*.lean`, comments included, except the metaprogram files listed by name in the script (every listed file must exist) | AC 2 ("checked with grep"), AC 3, L3, L9; TASK-3x Rules |
| C2 | Strict build | `lake build --wfail` | Any error or warning, including "declaration uses `sorry`" and a failing `#guard` | AC 1, L9 |
| C3 | Semantic audit | `lake test` (= `lake exe audit`; needs the oleans of `lake build`) | Rules R1–R8 below, on every declaration in modules under `KicsLean`, `Bench` and `Cleap.Prelude`; rule R9 on every theorem and every recorded generated declaration under `KicsLean`, `Bench`, `Cleap` and `CleapTests` | AC 2, AC 3, AC 4, L3, L9, L13, L20 |
| C4 | Self-test of C1, C3, C6 and C7 | `scripts/test-checks.sh` | C1 accepting `AuditFixtures/Bad.lean` or an exempt metaprogram named explicitly; C7 missing one of the five classical forms in `AuditFixtures/ClassicalText.lean`, or rejecting `AuditFixtures/ClassicalComments.lean` (the forms in comments only); C6 accepting two modules that differ; C3's report on the fixtures differing from `AuditFixtures/expected-audit.txt` (which includes fixture F5 of TASK-A1, `AuditFixtures/Classical.lean`); R9 against the self-test's exception list (`--self-test-exceptions`) differing from `AuditFixtures/expected-exceptions.txt` (a missing entry, an unknown name, a stale entry) | Guards C1, C3, C6 and C7 against passing vacuously |
| C5 | Audit of generated declarations: the three checks of D29 | part of C2: `Cleap/Bridge/AuditAll.lean` runs `#audit_generated` once, over the test tree, the source bridge's tests and the two fresh clients (step E3, C7; `Cleap/Tests/Audit.lean` keeps the cycle and count-gate audits) (`Experiments/Audit.lean` keeps step 3x's single walk) | For every declaration a generator recorded: **G1**, a plain definition (a theorem too for `generatedProofExt`), not unsafe, partial, `implemented_by` or `extern`. **Check 1, structural**: no generated declaration reachable from it (recorded by a generator, one of Lean's auxiliaries of one, or the Cleap library outside its tests) uses `WellFounded.fix`, `WellFounded.fixF` or `Lean.Order.fix`; no boundary, but user code called rigidly is not generated code. **Check 2, computation**: a generated definition depends on no axiom at all, up to the callees of its tier 2 calls, each axiom classified as computational (not executable) or logical; a bundle may have no computational axiom. **Check 3, dependencies**: a walk over every constant with no boundary, a path to each axiom; profile at most `propext + Quot.sound` for a generated definition, at most the three permitted axioms for a generated proof (R9 decides `Classical.choice`). Also an empty record, and a change in the pinned counts per profile. The profiles of headline theorems are pinned with `#axiom_profile`. `Cleap/Tests/AuditSelfTest.lean` holds fixtures F1–F4 of TASK-A1 and the earlier ones | TASK-3x Rules and acceptance 3; TASK-3y acceptance 7; TASK-3i J7; TASK-A1 V1–V3, D29 |
| C7 | Development rule in migrated modules | `scripts/check-classical.sh` | `open Classical`, the `classical` tactic, `Classical.byCases`, `Classical.em` or `Classical.choice` in the code (comments removed) of a module listed as migrated in the script: every `KicsLean` module, `Cleap/Prelude.lean`, `Cleap/PreludeProofs.lean`, and the `Cleap/Source/` modules of step S1 | TASK-A1 V6, L13 |
| C6 | Import-only compatibility | `scripts/check-compat.sh` | `CleapCompat/With.lean` and `CleapCompat/Without.lean` differing below their first line (the import); C2 builds both, and their pinned `#print` output makes any change in meaning a build failure | TASK-3y S3, L1 |
| CS1 | Source semantics stays independent | `scripts/check-source-deps.sh`; self-test `--self-test`, run last by `scripts/test-checks.sh` | A module under `Cleap/Source/` (library `CleapSource`, step S1) importing anything but `Init`, `Std`, `Lean` or an existing `Cleap.Source` module; imports are read by Lean's own header parser (`lean --deps-json`), so every import form Lean accepts is seen; the self-test fails if the fixtures `scripts/fixtures/source-deps-bad` and `source-deps-split` (import `KicsLean.Core`, the second with the name on the line after `import`) are not rejected for that import (D1) or the real tree is rejected (D2). Its axioms are pinned in `Cleap/Source/Axioms.lean` (D3, part of C2). Numbered `CS1`, not `C7`, so as not to collide with the audit checks of step A1 | TASK-S1 Rules, D1–D3, L15, D34 |
| CO1 | Imports of an owned lift's internal module | `scripts/check-owner-imports.sh`; self-test `--self-test`, run by `scripts/test-checks.sh` | A module outside the owner's modules importing an owned lift's internal module (today `Cleap.Std.ProdCore`, the product's derivation without its instances); imports read by `lean --deps-json`; one documented test importer (`Cleap.Bridge.ProdCoreOnly`, step P6 I4). The self-test fails if the fixture `scripts/fixtures/owner-imports-bad` is not flagged (O1), the real tree is flagged (O2), or an owner module listed in the script is not in `liftOwners` (O3) | TASK-B7 Y7, O8; D42 |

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
| R8 | Any axiom at all in a non-theorem declaration of `KicsLean.Core`, `KicsLean.Lifted`, `KicsLean.Rigid` or `Cleap.Prelude` | AC 3 ("`#print axioms` reports no axioms for any lifted definition") |
| R9 | A theorem or recorded generated declaration that needs `Classical.choice` through a root (a declaration of the package that directly uses a core constant needing choice) under which the exception list (`Audit/ExceptionData.lean`) does not name it; an unknown name on the list. A listed declaration that no longer needs choice through its root gives a warning, so the list only shrinks. The self-test fixtures (`Cleap.Tests.AuditSelfTest`) and the metaprograms (`Cleap.Meta`) are outside its scope | L13, L20; TASK-A1 V3, V4 |

The audit fails if it finds no declarations at all, so a wrong module list cannot pass vacuously.

## Design choices

**Text check and semantic audit, not one or the other.** TASK.md asks for a `grep`, which is simple and catches the keywords wherever they appear, but it can't see a `sorry` introduced by a tactic or macro, an axiom reached through a helper, or well-founded recursion that Lean chose without `termination_by`. The audit inspects what the kernel received and catches those, but it can't see source-level intent such as a comment. Each covers the other's gaps, so both run.

**Own audit tool rather than `lean-action`'s `axiom-audit` option.** The upstream option audits only the package's root namespace, while the lifted types are named `N.L`, `Bool.L` and so on, outside any `KicsLean` namespace. Its README warns it needs a recent enough Lean, untested here on 4.25, and it checks axioms only. The local tool selects declarations by module, which matches the layout, and also enforces R1–R6 and R8.

**Warnings as errors (`--wfail`).** Lean reports `sorry` only as a warning. Making every warning fatal catches it at build time and keeps the build clean of linter warnings too. If a specific linter proves noisy, it can be turned off by name in `lakefile.toml` rather than dropping `--wfail`.

**Golden-file self-test.** The fixtures' expected report is stored verbatim, so any change in what the audit reports, including a rule that stops firing, fails CI. The file is tied to Lean 4.25.0's auxiliary names (for example `_proof_1_1`) and must be regenerated when the toolchain changes: `lake exe audit --axiom-free AuditFixtures.AxiomFree AuditFixtures 2> AuditFixtures/expected-audit.txt`.

**Three checks, not one walk (TASK-A1, D29).** Step 3i's single walk stopped at any name registered as a rigid callee, so a registration elsewhere could hide a dependency (REVIEW-24-36 §4). Now only check 2 has a boundary, and it reads the boundary off the term being walked: a callee is skipped only where it is the function argument of a tier 2 combinator in that term, and registered. Check 3 has no boundary at all, so it reports the axioms of rigid callees too (`Nat.gcd` brings `propext`).

**Profiles are computed, never declared.** `none`, `propext + Quot.sound`, `propext + Quot.sound + Classical.choice` (only on the exception list), and anything else. The exception list is a typed Lean value, grouped by root, each with a reason and a next step; its names are checked against the environment when the audit runs. Step A1 emptied it (121 declarations through 16 roots at the start; `doc/reports/REPORT-A1.md`).

**The development rule is a text check with comments removed.** The resolved dependency check (R9, check 3) is the authority; the text check only catches a classical opening early, in the modules marked migrated. Unlike C1, it ignores comments, so a comment can say which classical lemma a proof avoids.

## Not yet covered

- Kernel replay with `leanchecker`: bundled only from Lean 4.28; on 4.25 it would mean building the external `lean4checker`. Worth adding if the toolchain moves.
- "Every lifted definition is structural" is enforced by R6 for all definitions in the package. Search (B14) and the bench are expected to be structural too, so this is not narrowed to the lifted modules.
