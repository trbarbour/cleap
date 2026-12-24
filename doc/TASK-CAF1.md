# CAF1 — Which Cubical results can CLeaP rely on?

24 December 2026 UTC · Assigned to Claude Code · [Parallel work and common checks](STREAMS.md#five-parallel-agda-assignments)

**Independently assess the reported logical and compilation defects.** Give Tim a reproducible, mode-specific recommendation for the existing core, erased clients and full Cubical proofs. Investigate a restricted fragment only to the extent justified by evidence.

Own `agda/caf1/` for isolated fixtures, experimental pins, a runner and expected observations. Start from main with landed CA7. Use [CU0](reports/REPORT-CU0.md), [CA7](reports/REPORT-CA7.md), [the independent review](REVIEW-CA7-CU0.md) and [CA8 §4](TASK-CA8.md#4-foundational-safeguards). Assess the landed code immediately. CA8 and CA9 need not be ready. Offer the other threads a method they can run against their exact revisions.

## 1. Isolate the evidence

* Run each probe in a fresh temporary tree with separate library registration and build outputs. Keep the pilot's package, include paths and interface caches out of the reproducer. Use no symlinks under `agda/`. Never import the probes into the development or place them under its normal test roots.
* Pin and identify each compiler, library, backend, GHC version and patch. Start with [the existing pin](../agda/toolchain.nix) and the isolated 2.9 comparison under `agda/newer/`. Record the library fix applied there. Use builtin-only reproducers where possible to separate compiler and library effects.
* Inspect current upstream issue discussions, proposed fixes and regression tests. Test a known affected revision, an identified revision containing each available fix and a suitable comparison without it. For a proposed change record its exact base and head. Prefer a single-change comparison. If unavailable, record the concrete obstacle and avoid attributing a difference to a particular patch.
* Never change the default compiler, library, CI or shared scripts. Provide one explicit command to run the isolated matrix and a second to run the ordinary pilot check. Mark any unavailable build, flag or dependency as untested or inapplicable.

## 2. Four independent questions

| Upstream case | Investigation and discriminating control |
| --- | --- |
| [#9032](https://github.com/agda/agda/issues/9032) | Reproduce the face-quantification example. Trace reduction before and after identifying interval variables. Explain why contradictory endpoint assignments matter in this calculation. Compare [#9034](https://github.com/agda/agda/pull/9034) or its successor with an ordinary valid face calculation. |
| [#9031](https://github.com/agda/agda/issues/9031) | Check the mixed-level Glue construction in isolation. Identify the universe assumptions and the first invalid judgement. Compare [#9033](https://github.com/agda/agda/pull/9033) or its successor. Keep a well-typed same-level Glue control and check effects on legitimate library uses. |
| [#8974](https://github.com/agda/agda/issues/8974) | Locate the fixing revision and test the missed face in conversion for Glue and universe composition. Include a valid boundary case. Establish which released or experimental versions actually contain the fix. |
| [#6990](https://github.com/agda/agda/issues/6990) | Separate the erased equality match from its use with univalence. Check the smallest relevant lemma in each applicable mode. For a compilable example compare the proved Boolean, checker reduction where available, emitted code and actual output. Include an explicit-map executable with a known answer. |

For each case try compatible, erased and full Cubical modes where the language admits the construction, plus no-Glue where available. Record effective flags including erasure and safety. Identify any driver-only assumptions. An unsupported import or missing primitive is different from rejection of the defective term. Full-mode compilation refusal says nothing about consistency of the checker.

Keep the postulated-univalence illustration in CU0 separate from evidence obtained using safe modules. For every claimed fix require that a nearby valid program survives. Preserve the first meaningful diagnostic. Classify acceptance of an empty inhabitant or disagreement with a proved result as an adverse finding. A green regression suite must never require such behaviour. Separate observation of historical defects from a pass criterion for candidate toolchains.

## 3. Assess actual exposure

Trace the transitive imports and options for representative compatible runtime, translation proof, full proof and erased executable roots. Include dependencies reached through the library and operations used internally by reduction. Compare this analysis with the limited primitive-name check. Demonstrate an indirect path on a disposable copy where feasible.

Classify each claim separately. Is a problematic feature unavailable, available but not observed, reachable through dependencies, directly exercised, or demonstrated to invalidate this claim? Distinguish logical inconsistency, incomplete reduction, a compiler refusing a mode and an executable disagreeing with a checked theorem. A possible dependency alone does not refute an individual proof. A corpus with no observed failure is insufficient for a soundness theorem.

Propose an enforceable restriction if one is defensible. State the allowed modules and options, the transitive check, positive and negative tests, and residual assumptions. Explain which checks are syntactic hygiene and what would require metatheory. If the only defensible recommendation is independent compatible proofs with provisional Cubical evidence, say so.

## 4. Decision on the toolchain

Before recommending a candidate pair, run the existing positive, refusal, generation, mutation and execution tests on an isolated copy, with the required library changes identified. Compare verdicts and costs. Explain changed diagnostics individually. Where the full comparison cannot run, report the remaining gap and withhold a promotion recommendation. No proof of general consistency or backend correctness is expected.

Escalate a concrete contradiction affecting a current claim or a wrong executable answer to the coordinator as soon as identified, with exact revision, flags and reproducer. Continue independent tests. Keep external drafts unsent. Tim decides contact, pin changes and any strengthening of assurance.

## Evidence and decision

Follow the [common checks and handoff](STREAMS.md#five-parallel-agda-assignments) in a separate PR. Write `doc/reports/REPORT-CAF1.md` and `doc/trace/CAF1.md`. Link every verdict to a definition, proof, executable result or precise obstruction. Distinguish formal results from examples and proposed generalisations.

Return the version-by-mode matrix, reproducer provenance, logs or stable excerpts, causal analysis and confidence for each claim. Give separate recommendations for current research, future production assurance and any upstream follow-up. List blockers for reconsideration and the checks that would resolve them.
