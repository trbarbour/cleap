# Independent Lean work during the #478 round

24 December 2026 · [Review](REVIEW-LEAN-DURING-478.md) · [Dispatch](STREAMS.md#independent-lean-work-during-ci) · [Fixed baseline](https://github.com/trbarbour/cleap/tree/b3d205366e05fb6bdd29e8cdbfbea76871676dc2)

## Start now

All ten tasks are available independently. Check for existing owners before dispatch. Give spare slots first to V32, REP12, M20, M21 and I29. Keep the owners of open PRs responsible for their fixes, including CI failures. Confirm I25's status with its owner. No task here takes over I25, changes the validator or starts a second version of a pending command.

- Read these instructions from the merged planning PR. Use `b3d205366e05fb6bdd29e8cdbfbea76871676dc2` as the common experimental baseline. It includes REP10 and M18. Record the exact starting revision. Use one branch, worktree, local build directory and output directory per task. Never edit a sibling checkout, update its branch, clear its cache or run a second integrator.
- Reports on open heads are questions and regression ideas only. Import only landed code at the baseline. No copying unpublished modules, assuming pending theorems, importing a sibling result or treating a PR's generated data as an oracle. If a required result is missing, state a conditional lemma with the premise explicit and prove a small instance directly, or give a counterexample. Do not introduce axioms.
- For code S use new `Cleap/Bridge/S*.lean`, `Cleap/Tests/S*.lean`, optional `scripts/s/` (lower-case code), `doc/reports/REPORT-S.md` and `doc/trace/S.md`. I29 uses only its script directory and documents. Use unique namespaces, fixture names and seeds. Keep experiments downstream. No shared generator, runtime, reader, solver, audit, workflow, design or coordinator edits. No new public commands. If necessary run an alternative on a disposable copy and commit a reproducible driver.
- Follow the [delivery rules](STREAMS.md#delivery-for-each-lean-assignment) and [checks](CHECKS.md). Preserve Lean 4.36.0, L13, D29 and existing stricter limits. Supply required task-local pins, inventories, imports and test entries. Each owner prepares mandatory additive registration edits in their own tree. The integrator alone reconciles overlaps on the selected branch against current main. Regenerate from inputs, inspect intended additions, run inventory and check E3 company files. Never hand-merge generated lists by accepting one side.
- Keep local development separate from CI submission. Announce readiness with exact base, head, paths, checks, shared additions and blockers. Submit once ready and coordinated. Avoid repeated pushes while waiting. Only the integrator refreshes the selected PR. Respect existing green gates and review requirements. Heavy benchmarks get separate time slots across Lean and Agda. If an existing task expands into a path, keep the new experiment local and isolate the overlap before submission.
- Each report must connect acceptance tests to declarations or reproducible evidence, describe assumptions and failures, and distinguish a proof from a finite check. Record local commands, CI still required and any changed result after integration. Return a smaller proved theorem and a minimal obstruction if the full claim fails. A negative finding is useful.

## V32

**Does a theorem in the environment name exactly the unit a client thinks it does?** Work from [V30](reports/REPORT-V30.md) and [the current checker](../Cleap/Bridge/V24Checker.lean). Own an independent, read-only inspection of theorem statements after elaboration. Leave repairs, templates and policy with the current validator owner.

1. Inventory admitted filter units at the baseline. For each, identify the statement, declaration, level, fuel, matcher, term, table, type and instance. Record which links can be read directly and which require reduction. Never infer correspondence from a substring or the mere presence of a constant.
2. Write a local inspector for a precisely stated fragment. Compare the ordered argument spine against an independently supplied manifest of expected names and parameters. Preserve binder renaming. Distinguish unknown, malformed and demonstrably different. Give a structural lemma for the represented fragment and specify the trusted extraction.
3. Test two valid units with swapped evidence, a correct name hidden in an unused argument, a wrapper projecting a box, another instance, a stale imported declaration and an innocent alias. Include the same declaration examined in two importing modules. Record disagreements with current checking without suppressing any refusal.
4. Return a matrix of claims the statement establishes and claims still requiring body, reader or occurrence evidence. No new exception and no reliance on #487.

## REP12

**Which differences in site numbers are harmless?** Use [REP2](reports/REPORT-REP2.md), [REP7](reports/REPORT-REP7.md) and the existing C6 evaluator. No matcher or reader changes.

1. Reproduce a closed choice-free helper before a choice, after it and in one field only. Compare the written places, allocation paths and actual demanded alternatives. Freeze the expected origin table separately. Include a helper that does allocate, a shared binding and two fresh calls.
2. Define a partial injective correspondence on live identities from the two static allocation descriptions. State what order it preserves, how it acts on path suffixes and what happens at an unmapped demand. It must be fixed before seeing answers and coherent across levels. Give a proof for a small typed fragment, including translation of a partial decision map.
3. Prove preservation of one demanded step and extend as far as possible to waiting place, value, events and unused input. Test swapping two live sites, joining fresh invocations, splitting a shared one and shifting an unused position. Compare with literal equality and a numbering scheme that skips pure calls. Identify exactly which differences each relation erases.
4. Leave the original identity-sensitive theorem intact. No inference from a shared output bag or a per-trace choice of renaming.

## REP13

**Private root renaming for number branches.** Use [REP10Branch](../Cleap/Bridge/REP10Branch.lean) and [REP10Exact](../Cleap/Bridge/REP10Exact.lean). Limit the first theorem to a finite swap fixing visible roots and preserving suffixes. Keep source allocation numbering out of this study.

1. Define the swap and its inverse on a branch, map keys and alias targets, log keys and atom references. Account for the typing context, posts, pending term and future supplies. State disjointness and freshness premises explicitly.
2. Prove transport of joint satisfaction by reindexing valuations. Separately show a probe or one binding step commutes with the swap on an executable fragment. Show how to use `SameBranch` after bringing both sides into one namespace. Give the child correspondence needed for induction.
3. Repeat the private-name collision and guard-key collision controls. Add a term referencing the old root after only the branch is renamed, an alias to a visible root and an independent sibling allocating later. Show why freshness only at the initial map may fail.
4. Report which ordering, refusal and cut claims survive. Solver labelling after log preparation and runtime migration are outside scope.

## REP14

**Does inserting a closed program at a use agree with binding its code first?** Work solely in [REP5's original language](reports/REPORT-REP5.md). No constructor-demand extension.

1. Define capture-avoiding weakening and substitution through the typed environments for a closed bit or pair term. Specify how the supply and source labels are assigned at each invocation. Separate a single syntactic hole, multiple references to named code and multiple uses of a shared value.
2. Start with one use under an unrelated binding. Prove an evaluator equation or the strongest valid observational comparison for every list of alternatives. Extend to a second use and a conditional that ignores one branch. Keep waiting place and unused suffix as well as values and events.
3. Include shadowing, a choice in the surrounding binding, two coins at one place, a skipped invocation and a shared coin read twice. Show a counterexample to replacing code by sharing. If literal identities shift, explain the difference using a fixed example and prove what survives without assuming REP12.
4. State whether the existing context theorem can now cover a hole below a binder, with the exact grammar and an explicit boundary.

## REP15

**One Boolean conditional as a generated consumer.** Start from [REP2Alike](../Cleap/Bridge/REP2Alike.lean), [REP3](reports/REPORT-REP3.md) and ordinary generated fixtures. Own hand proofs only. No dependency on the pending four-query bridge or the written-match command.

1. Pick a closed generated conditional with unequal branches. Give equations for the actual generated Boolean matcher at zero and successor. Identify failure, cut, choice and guard cases. Explicitly exclude holes unless you have the necessary law.
2. Relate the selected continuation to a supplied C6 conditional. Prove one all-level comparison for the real lift and generalise the branch rule if possible. Check supply to the condition and selected branch. Preserve laziness of the other branch.
3. Exercise a choice in the condition, an unused choice, a shared condition read again and exchanged arms. Compare the demands and counts at a sufficient and a truncated budget. Distinguish an unsupported proof from a refuted claim.
4. Return the exact interface a future command would need, including a name check independent of reduction. Do not alter REP6 or take on the pair-swap arm.

## M20

**Read a requested sum of natural numbers.** Start from [M15](reports/REPORT-M15.md) and [M18](reports/REPORT-M18.md). Own the equation reader and its proofs only. Keep the rule library fixed.

1. Begin with `pinnedSum`. Specify a grammar of supported results built from constants, unknowns and addition. Interpret repeated operands by adding coefficients. Preserve variable order and the input environment. Distinguish unsupported syntax from an inconsistent equation.
2. Emit the two inequalities for equality to the total requested value. Prove evaluation agrees with the linear form and that every derivation supplies a solution. Check one nonnegative vector against the reconstructed system and conclude only exclusion of that request.
3. Test `a + b`, `a + a`, a constant, a known environment entry, a satisfiable request, a changed request and a nonlinear or unrecognised form. Replay a vector with rows exchanged and with an invalid sign. Keep a valid old single-unknown case as a control.
4. Report what would change for exactness, negative diagnostics and text. No adoption, new constructor or assumption about M17's candidate ordering.

## M21

**Recover positive answers left open by guard search.** Use the committed [M15 residuals](../scripts/m15/residual.tsv) and its [generator](../scripts/m15/Measure.lean). Use no new outcome file from a pending branch.

1. Reproduce the eleven recorded result witnesses. Check dimensions, natural values, guards, environment and requested result independently. Identify the gap between satisfying the extracted rows and deriving the original term. Prove that implication for one named restricted grammar or exhibit a concrete obstruction.
2. Implement a small deterministic bounded witness search on the remaining original open rows. State the bounds, order, tie breaks and work counter. Treat a timeout or exhausted box as inconclusive outside that box. Recheck all successes on the original requests. Explicitly separate externally suggested points from Lean-checked derivations.
3. Include a contradictory system, a fractional-only example with a proof for that example, an off-by-one witness, the right guards with the wrong result and one system where 0 and 3 are both requested. Test that swapping environment entries matters.
4. Report distinct request IDs, overlap with stored results, kernel costs and how a supplied positive witness could be used without changing a negative certificate's scope. Do not infer any unknown result count from M17.

## M22

**Can pivot order reduce bounded elimination stops?** Use [M14Find](../Cleap/Bridge/M14Find.lean) and the frozen generation recipes in [M14](reports/REPORT-M14.md). No new equation language or table dispatcher.

1. Compare the existing order against choosing the smallest projected next row count. Include retained rows and nonnegative-variable rows. Use deterministic ties. Preserve the exact original row coordinates of every multiplier. Keep final-pivot sharpening confined to the last remaining variable.
2. Give a Lean proof that every returned vector is checked by the original predicate. Prove the budget accounting or check it independently trace by trace. Preserve the existing pair path first. Keep 500 rows, 500 total combinations and magnitude 10⁹, and compare at 200 as a control. Account separately for the cost of scoring pivots.
3. Replay E and a fixed A–C control sample, including E:197, E:338 and E:341, under explicit process limits. Record newly solved and lost IDs, stops by reason, peak memory, time and replay cost. Include a tie, an exact threshold, a case with no positive or no negative rows and a misleading cheap first pivot. Never run the unlimited stress case.
4. Compare worst cases as well as totals. If a different order changes a successful certificate, explain how an opt-in retry would preserve it and charge both attempts. Make no completeness claim from a completed miss.

## I28

**Check the natural-only premise without splitting a large generated function.** Read [PairGen.emitNatOnly](../Cleap/Meta/PairGen.lean) and the actual `PairComplete.NatOnly` statement. Derive the test independently. Leave `ctx_flat`, shared-binding tactics and registration untouched.

1. State precisely which site kinds and type codes are allowed. Distinguish this property from flatness. Prove a sufficient finite decision rule for a local table, including the direction of reversed paths, the bound, the default outside it and termination of any delegated check.
2. Apply it to actual generated contexts. Start without calls, then try one delegated context. Report an explicit refusal for uncovered shapes. A truncated table must never certify an unchecked suffix. Include empty, sparse, duplicate, non-natural, nested path and too-small-bound controls.
3. Compare the old and trial proof of the same proposition on a fixed set of existing eligible queries and a many-site family. Record success, semantic rejection and resource exhaustion separately. Measure proof size, heartbeats, construction and kernel time, with the generator and registration path held fixed.
4. State the minimum prerequisites for reuse in a command. No import from I26, no emitter change and no raising common heartbeat limits.

## I29

**Can local checks detect generated-list conflicts before a refresh?** Offline engineering study using [the integration log](integration/merge-log.md), [CHECKS](CHECKS.md) and landed history. No live queue, new workflow or existing script changes.

1. Select a small set of historic clean merges and textual conflicts from rounds 3.16–3.17. Include an inventory that was out of order despite a clean merge and an example that needed no repair. Freeze commit IDs, inputs and expected changed paths. If history is unavailable, use deterministic synthetic fixtures and label them.
2. In disposable local trees, compare textual merge status with generator output and inventory checks on the combined tree. Include E3CompanyV5/V7, an omitted entry, a duplicate, an unrelated change and both addition orders. Distinguish an unavailable build input from a real mismatch. Never write to a live worktree.
3. Return a read-only report of affected lists, conflicting owners, reproducible commands and likely repair cost. Measure detection time, remaining false positives and missed cases. Never claim a clean preflight replaces CI. Test missing objects, stale bases and repeated execution.
4. Recommend whether a cheap check belongs at readiness or only at the front. Do not push, refresh a PR, use credentials, change the merge queue or modify a check to make a fixture pass.

## After the reports

Return separate results as they become available. The coordinator compares V32 with the final V31 diff, REP12–15 with the landed representation theorems, M20–22 with the final solver interface, and I28 with the costs of I25 and I26. Compare I29 against real integration waits before proposing automation. Make each comparison on actual landed versions. Disagreement is a review result. Only a subsequent decision can change production or CI.
