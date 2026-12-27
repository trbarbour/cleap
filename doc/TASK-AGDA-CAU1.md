# CAU1 — Agda usability and documentation

**Tim has reserved one Claude thread for this work.** The first goal is for Tim to run a generated program, change its meaning and check his prediction with Agda using the guide alone. Continue with one small, testable improvement at a time.

## Dispatch

The CA coordinator assigns one owner and a separate worktree. Reuse the existing thread if one is already doing this work. Keep the slot through changes of research round and record a successor if the thread ends. This is part of CA and uses the [same integration queue](../CLAUDE.md#pull-request-integration). No other CA study needs to wait for it.

**Start now.** Read [the tutorial](https://github.com/trbarbour/cleap/blob/f9656b0f4eafba639adfa1c7dac55818ddc2bc2e/doc/GETTING-STARTED-AGDA.md) from [#1042](https://github.com/trbarbour/cleap/pull/1042). Check for a revised head or landing before beginning. Record the guide revision separately from the source revision it asks the reader to run. The original guide selects [73d6ec9b](https://github.com/trbarbour/cleap/tree/73d6ec9bcf1d7d2f39282d86f8a846a5bebb0422). Only the instructions come from the review branch. Build the indicated landed source in a disposable copy.

## First assignment — reproduce the first session

1. Follow the guide in order on x86-64 Linux with Nix. Start without local Agda build products. Record the platform, pinned tool versions and whether the Nix store was warm. Separate toolchain setup from time to the first answer. Record the first place you need information outside the guide **before** consulting the implementation.
2. Run the compiled driver. Compare exact rows, order and status with [the vectors](../agda/ca11h/vectors.txt). At target four and bounds four and two, fuel five and six give the same three pairs. Require cut at five and exhaustion at six. Check an impossible payment at insufficient and sufficient fuel, the other store and the deliberately independent draw.
3. Create the guide's `MyPayment.agda`. Check the original claim, change six to five and verify the error concerns status. Restore six and check again. Run the general proof and guarded-client checks on the unchanged sources. A missing module, tool failure or timeout cannot count as an expected rejection.
4. Follow the denomination edit and rebuild in the separate output directory. Require `exhausted (4,0) (1,1)`. Check that the original equality fails on the rows and that the revised one passes. Keep the old binary as a control. Restore the example and rerun the original check. Explain which general results still concern twos.
5. Repeat the corrected instructions from a fresh copy. Separately try current landed main at a recorded SHA. Report any difference before recommending a new tutorial revision. If the environment prevents a step, record the exact blocker and the last successful command. Keep the unrun portion open.

## What to land

Correct the smallest obstacle in the guide and verify the fix. If #1042 is open, give the reproducer and correction to its owner through the coordinator. Avoid a competing edit. After landing, base guide fixes on current main. If the exercise works as written, leave the guide alone.

In a short PR titled with **CAU1**, start or update `doc/reports/REPORT-CAU1.md`. Record the two revisions, commands, actual outcomes, setup and first-answer times, first point of friction, fix and retest, remaining issue and next exercise. Distinguish a simulated first use from feedback Tim actually supplied. Keep the report useful to the next owner without a transcript. Leave the handover, dispatch lists and shared README to their existing owners.

The first pass is complete when the documented commands reproduce the successes and expected rejections, the original checkout is unchanged, and another reader can repeat the run without a private workaround. A green documentation check alone cannot establish this.

## Continue after the walkthrough

Take Tim's first reported obstacle next when available. Otherwise try writing a second problem in a separate client without editing the study sources. For example, fit stock lengths one and three into a run of four, then add one unit of connector cost per long piece. With at most four short pieces and two long ones, predict the change from (4,0), (1,1) to (4,0), (0,1). Identify the imports, declarations and proofs that the author must supply. Test an impossible case and an insufficient limit too.

Use the experience to improve one recurring difficulty at a time, such as starting a client, understanding an unsupported guard, or resuming a saved search. Keep each change independently reviewable. Include a before-and-after example and a check against actual behaviour. When blocked on a pending feature, work on a landed example.

Keep the [two audit classes](ARCHITECTURE.md#agda-audit-classes-and-strictness), constructive guarantees, pin and search semantics intact. Route proposed new shared APIs, defaults, workflow changes or changes of guarantee to the relevant owner and Tim. This assignment authorises usability and documentation work, with no change to host policy.
