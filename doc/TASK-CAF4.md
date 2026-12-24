# CAF4 — Prepare an Agda contribution for issue #6990

**Assigned to Claude Code. Independent of CA11 and CAF3.** Prepare a small, independently reproducible example for Tim to assess. Keep every proposed upstream message **unsent**. The CLeaP PR is internal project work. Tim decides whether, where and when to communicate. Do not post comments, open upstream PRs, contact maintainers or upload examples elsewhere.

## Question and scope

[Agda #6990](https://github.com/agda/agda/issues/6990) already describes a Boolean proved false that prints true, identifies the warning and discusses rejecting the offending match. The original executable example uses postulates. Can we supply a smaller regression test in which all mathematical content checks under `--safe` with only Agda builtins and local definitions, and the only postulate in our files is for output? What exactly does a fatal-warning policy prevent?

Read the current issue, linked work and relevant tests before drafting. Compare with [CAF1](reports/REPORT-CAF1.md) and [CAF2](reports/REPORT-CAF2.md). Record date, URLs, tested revisions and any intervening fix. If an equivalent test already exists, explain the overlap and recommend silence unless there is specific new evidence.

## 1. Produce a standalone example

* Copy the smallest required closure from [ErasedMatch](../agda/caf1/probes/ErasedMatch.agda), [I6990](../agda/caf1/probes/I6990.agda), [I6990Proof](../agda/caf1/probes/I6990Proof.agda) and their dependencies. Preserve module boundaries where modes matter. Remove unrelated definitions and all dependence on CLeaP, third-party libraries, local registration and cached interfaces. Credit the original example. Document every remaining assumption.
* Retain the erased proof of `Path flipped false` and the record tying that proof to the actual Boolean. Show the exact expression consumed by [MainI6990](../agda/caf1/programs/MainI6990.agda). Distinguish a checked erased proof from evaluation to a normal form. Inspect the generated Haskell for that value and the output path.
* Keep [Print](../agda/caf1/programs/Print.agda) and the executable entry point separate. Identify the trusted I/O postulate and foreign binding. No proof module may import them. No added axioms, holes, replacements or disabled safety checks in the mathematical example. Check the proof closure independently before compiling the driver. Do not describe the whole executable as safe or postulate-free.

## 2. Run the evidence matrix

Use the CLeaP pin, the latest released Agda and current upstream master, recording precise versions, SHAs, backend, GHC, OS and effective flags. Deduplicate identical revisions. Use a fresh directory per compiler and policy. Start with ordinary user commands requiring no project checkout. Provide a one-command replay and the short underlying commands. Keep the warning visible in the primary example.

| Policy | What to establish |
| --- | --- |
| Default warnings | Does the match check with a warning? Does the proof check? What does the compiled program print? |
| Project-wide `-W error` | Identify the failing clause and diagnostic where the warning blocks checking. Stop that row at the failed stage. |
| Same policy with a local override | Change only the offending module's warning option in a separate copy. Record whether that changes the verdict. Preserve the exact diff. |
| CAF2 diagnostic settings | Reconcile the result with the recorded matrix, including any library or flag differences. |

For every row run the [explicit-map control](../agda/caf1/programs/MainExplicit.agda) through the same output path. It must prove and print false. Also exercise both literal Booleans through the printer. Record commands, proof result, diagnostics, backend result, exit status and stdout separately. Reject stale binaries. Infrastructure errors, missing tools, wrong diagnostics and failed controls are inconclusive. If a version now refuses the match, identify the cause and first relevant change if feasible. A warning barrier alone does not demonstrate a semantic fix.

Propose a minimal upstream regression test at the faulty match and a passing neighbour. Explain what a type-checking test catches and what still warrants an execution test. Follow current upstream test conventions on a disposable copy. Do not prescribe a particular change to the type checker without evidence.

## 3. Independent verification and proposed message

Hand the standalone bundle and instructions to a different reviewer for a clean replay, without CAF1/CAF2 tooling or cached outputs. Have them trace the proof to the printed value, inspect the actual options and compare with the issue. Record reviewer, revision, commands, raw results and discrepancies. If no independent reviewer or build is available, mark that check pending and complete the other work. Leave human review and release of the exact text to Tim.

Write an **unsent** comment of at most 250 words excluding code, suitable for the existing issue. Acknowledge the original report, identify the incremental evidence, give tested versions and shortest commands, show the warning and output, disclose the I/O boundary and offer the test. Make it understandable without access to this repository. Omit project internals, local paths, speculation and claims of a new inconsistency. Recommend send, revise or withhold, with reasons. A negative recommendation is a valid result.

## 4. Separate follow-up advice

* Check [#9033](https://github.com/agda/agda/pull/9033), [#9034](https://github.com/agda/agda/pull/9034) and their current tests. Identify any genuinely missing regression coverage. Treat the negated face in `mkGComp` as a question unless demonstrated. Avoid duplicating the existing contradiction in [#8974](https://github.com/agda/agda/issues/8974).
* Revisit [CU0](reports/REPORT-CU0.md) and [#3753](https://github.com/agda/agda/issues/3753). Prepare a separate short, unsent discussion outline about compiling transport along explicit equivalences. Name one motivating client, its runtime requirements, the current explicit-map alternative and one question for maintainers. Distinguish this restricted experiment from compiling arbitrary full Cubical terms. No backend implementation or commitment is assigned.

## Ownership and handoff

Use one separate worktree, branch and CLeaP PR. Own only `agda/caf4/` for the isolated bundle, replay and sanitised evidence, `doc/reports/REPORT-CAF4.md`, `doc/trace/CAF4.md` and `doc/NOTE-AGDA-UPSTREAM.md` for clearly labelled drafts. Keep deliberate counterexamples outside pilot discovery, verified roots and production imports. No symlinks, build products, shared script, CI or pin changes. Run [the pilot check](../agda/scripts/check.sh) as well as the separate replay. Report the tested base, limits and outstanding review explicitly. Follow the [integration queue](../CLAUDE.md#pull-request-integration). CAF4 does not gate the CA11 joint review.
