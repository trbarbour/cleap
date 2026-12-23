# Upgrade brief — Lean 4.25.0 to 4.37.1

22 December 2026 · [Starting tree after #351](https://github.com/trbarbour/cleap/tree/0904a8c94a5690b46a387a215f0d8fe0fbec48a4) · [Maintenance convention](CHECKS.md#integration-rules) · [Design trace](trace/lean-4.37.1.md)

## Decision

**Make Lean 4.37.1 the next toolchain target.** Port the existing tree in a dedicated implementation PR before converting more modules or tuning proof performance. Change the pin and make the compatibility edits needed to preserve the present contracts. Use intermediate releases only to isolate a failure. Keep new language features, wider module conversion and removal of working compatibility lemmas in follow-up PRs.

**Stages (23 December).** A trial found that 4.37 puts the axiom of choice under every proof by `omega`, which L13 forbids. So the work goes first to 4.36.0 and to 4.37.1 after a decision on L13. [Step I17](TASK-I17.md) says how. The comparisons and controls below apply to each stage.

This document commissions the port. The [pin](../lean-toolchain) is still 4.25.0. No result below claims that CLeaP already passes on 4.37.1.

## Why now

[I15](reports/REPORT-I15.md) found that asking for an equation inside a proof could change the public artifact even when clients could not unfold the definition. [I14](reports/REPORT-I14.md) found repeated equation generation expensive. Both findings came from 4.25.0. The compiler has since changed the relevant mechanisms.

| Upstream change | Action for CLeaP |
| --- | --- |
| [4.27](https://lean-lang.org/doc/reference/latest/releases/v4.27.0/) stabilised modules and made `experimental.module` redundant. [4.32](https://lean-lang.org/doc/reference/latest/releases/v4.32.0/) changed the default `do` elaborator. | Remove obsolete flags from the package, scratch projects and direct Lean invocations together. Check generated terms and elaborator diagnostics. |
| [4.36](https://lean-lang.org/doc/reference/latest/releases/v4.36.0/) stopped exporting equations needed only inside proofs and private extension data. It also reduced the cost of realising equations in large files. | Repeat I15 and I14 before generalising the 4.25 workarounds. Measure CLeaP itself. |
| [4.37](https://lean-lang.org/doc/reference/latest/releases/v4.37.0/) retains local bindings in equation lemmas, changes the dependencies of `WellFounded.fix` and changes the representation of imported constants. | Review sharing, constructivity and artifact readers independently. |
| [4.37.1](https://lean-lang.org/doc/reference/latest/releases/v4.37.1/) is the stable patch release of 17 December. | Pin `leanprover/lean4:v4.37.1` exactly. The module changes of interest arrived before this patch. |

## 1. Establish a comparison that can explain failures

1. Record the actual base SHA, Lean and Lake versions, build options, runner class and cache state. Use separate clean worktrees and stores for the baseline and candidate. Check that CI's toolchain-specific cache keys still separate them. Do not restore a 4.25 build directory under the new pin.
2. On the old pin run the existing [checks](CHECKS.md). Save the build and test logs, inventory, coverage, audit findings and exceptions by root, generated evidence and per-module pins. Capture I15's full experiment and I14's two edit measurements before changing the compiler.
3. Change the pin in the port PR, keep Lean core as the only dependency and record the first failures. Separate mechanical API and syntax adaptations from changes to proofs, generated declarations or test expectations. Keep the existing warnings and panic checks.
4. Run the same comparisons on the candidate. Recheck on the integrated tree if main advances. Separate differences introduced by intervening CLeaP changes from compiler effects.

## 2. Protect the constructive core

In 4.37 a definition using `WellFounded.fix` can acquire a reported dependency on `Classical.choice` even though its executable behaviour and defining equations are unchanged. An axiom dependency and an inability to execute are different findings. L13 constrains both provenance and executable witnesses.

* Start with a small comparison outside the verified library. Inspect `#print axioms WellFounded.fix`, a definition actually compiled through it, and a structurally recursive control on both versions. Check the declaration bodies to ensure the examples exercise the intended recursion schemes.
* Run R6, R9, the generated-code checks and [E4Boundary](../Cleap/Bridge/E4Boundary.lean). The last walks a defined scope. A clean structural walk alone cannot rule out a new transitive dependency through a Lean library theorem. Compare the complete affected declaration sets and identify the first dependency introducing each new assumption. Include rigid callees and their reported profiles.
* Preserve the distinction between a genuine axiom, an unavailable imported body and a missing declaration. Exercise [bodyOf and requireBodies](../Cleap/Meta/Body.lean) through a second import. A walk requiring a missing body must refuse. Ensure deliberate negative fixtures still fail for the intended reason.
* For a new forbidden dependency, prefer an existing constructive lemma or a structural definition with the same specification. Keep the change small and prove its contract. **Do not weaken L13, enlarge the exception list, narrow audit coverage or reclassify a declaration to obtain a passing build.** If a required guarantee cannot be preserved, identify the smallest failing example and retain the old pin on main pending a design decision.

## 3. Preserve the language across elaboration

[Q16](trace/Q16.md) is the control case. At the recursive coin example, a single bound call read twice must yield only 0 and 2. Keep a second program with two independent calls that admits 1. Test from the original surface declaration through the stored skeleton, generated arm and observed answers. Two readers starting from the same changed pre-definition can agree on a mistake.

The new equation-lemma behaviour does not establish preservation at declaration time. [Lean 4.37.1's pre-definition code](https://github.com/leanprover/lean4/blob/v4.37.1/src/Lean/Elab/PreDefinition/Main.lean) still contains `betaReduceLetRecApps`. Retain the recursive-call marks and the declared-body check in [Surface](../Cleap/Meta/Surface.lean). Avoid blanket reduction of local bindings to make expression comparisons pass.

Recheck structural and mutual recursion, matcher recovery, unused failing arguments, supply positions and scope-qualified call identity. Run the [V24](reports/REPORT-V24.md) valid and invalid evidence cases. An altered operation table, repeated independent site or stale theorem must still be detected. Preserve the distinction between clearing G3 and accepting a list recursion. Check generated names, registration, rollback and proof profiles. Classify changed diagnostics separately from changed acceptance, evidence or answers. Review every pin change against the declaration it describes.

## 4. Revalidate the module boundary and its tests

Run `python3 scripts/module_experiment.py --headers` on both pins. The abbreviated self-test omits the proof-only equation cases that motivated the upgrade. Compare the public and private outputs within each toolchain after each edit. Binary equality across compiler versions is not an acceptance criterion.

**Expect a specific test conflict.** The [CH2 fixtures](../scripts/checks.d/151-I15-hidden-bodies.sh) named `leak` and `private-leak` currently require a failing inspection after a proof uses `simp` with a definition. A successful compiler fix can make these fixtures fail their own expectations. Inspect the public file before changing either test.

* If a proof-only equation disappears, promote that case to a positive regression. Show that a private body edit stops at an ordinary converted client. Test mixed legacy clients separately.
* Keep an independent negative control for the detector. Use a deliberately exported equation if the compiler permits it. Otherwise factor the classification over supplied declaration data and inject a synthetic forbidden equation alongside a real compiled clean fixture. Prove the detector still rejects the bad input even if the compiler no longer emits it naturally.
* Keep an exposed-body control that changes an observed reduction and a generator control that changes emitted output. Compare incremental results with a clean rebuild. Exercise both a local meta import and an intended re-export.
* Recheck [public-file.lean](../scripts/public-file.lean), [module_files.py](../scripts/module_files.py), [the header reader](../scripts/lean_header.py) and [I15Client](../Cleap/Tests/I15Client.lean). Confirm that hidden names and bodies remain inaccessible to ordinary clients. Preserve the negative tests even if message wording changes.

## 5. Validate integration and decide

Run the normal CI matrix and a cold build on the final port head. The local core commands are `lake build`, `lake test`, `lake exe inventory` and `lake exe coverage`. They complement the script checks and isolated CI jobs.

**Run the full CM1 memo comparison on the candidate.** The current [workflow](../.github/workflows/audit-full.yml) watches audit sources and its own files. A pin change alone does not trigger it. Add `lean-toolchain` to its PR paths in the port PR and test that the integration script recognises the trigger. Confirm the workflow actually ran on that head. If necessary, dispatch it on the candidate branch and verify its SHA. Retain the sampled checks and both traversal orders.

Repeat the I14 edits to Lift and Extract from fully built trees on matched hardware. Record elapsed time, work summed over modules, longest chain and modules actually elaborated. Include a warm cache run and the slow A7Tests and AuditEqual timings. Report the cost of the initial cold build separately. A faster upstream benchmark is no evidence of a local speedup.

**The port report should let a reviewer decide from four comparisons.**

| Comparison | Evidence to attach |
| --- | --- |
| Semantics | Paired examples and negative controls, with reasons for any changed output, refusal or generated evidence |
| Trust | Audit differences by root, inventory and coverage reconciliation, deliberate failures and full CM1 result |
| Build correctness | Clean and incremental agreement, isolated cache identities, module visibility and regeneration controls |
| Cost | Comparable before/after results and remaining sources of delay, with regressions explained |

Merge the port only when the required checks pass and the semantic and trust differences are accounted for. If a change breaks a guarantee, keep the previous pin and its compatible source together. After acceptance, resume the [module plan](TASK-MODULES.md) through a real client. Review I15's sixteen private lemmas individually. Keep those expressing useful laws and remove compiler workarounds only after demonstrating equivalent visibility, proofs and rebuild behaviour.
