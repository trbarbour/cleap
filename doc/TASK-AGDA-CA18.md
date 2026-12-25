# CA18 — connecting the Agda studies

25 December 2026 · [Review](REVIEW-AGDA-THROUGH-621.md) · [Stream](STREAMS.md#agda-after-ca17)

## Dispatch

Use [main at #621](https://github.com/trbarbour/cleap/tree/e246aad5c507151036597e348246ab60e8d795b5) for each new start, including unclaimed [CA15A](TASK-AGDA-CLP.md#ca15a). Record `e246aad5c507151036597e348246ab60e8d795b5`. CA14C is landed and reviewed. Read these instructions separately. Preserve existing owners, including outstanding CA16E, CA17E or CAF6 work if assigned. Check worktrees, local reports, open PRs and grouped landings before allocating. If an earlier study covers the question, record the overlap and move on.

Offer up to **four concurrent Agda study slots** including parked branches and PRs awaiting integration. Count existing work first. Fill vacancies in order with CA15A, CA18A, B and C, then D through H as slots reopen. Skip claimed work. Give ready earlier work priority. This supersedes the CA17 dispatch limit. Slow or stop new starts if CI repairs or review are falling behind. A slot reopens on landing or explicit withdrawal.

Use separate local worktrees and build directories. No imports, expected outputs, proof assumptions, measurements or generated files from pending work or siblings. All CA18 tasks depend only on the recorded tree. Keep that base until selected. One coordinator schedules publication across streams under [repository rules](../CLAUDE.md#pull-request-integration). Use established batch tooling and limits only while the pilot is active. No manual grouping or mixed Lean and Agda batch. Refresh only selected work, inspect changed dependencies and rerun checks against the actual integration base. No shared adoption in this wave.

## Common acceptance

* For CA18A own only `agda/clients/CA18A/`, `agda/test/refused/CA18A/`, `agda/ca18a/`, `agda/caf3/inventory/CA18A.tsv`, `doc/reports/REPORT-CA18A.md` and `doc/trace/CA18A.md`. Substitute the task code throughout. CA15A retains its own brief and matching inventory. Use private modules and scripts. Leave shared sources, registries, generator, previous studies, instructions, CI, toolchains and Lean alone.
* Apply [both audit classes](ARCHITECTURE.md#agda-audit-classes-and-strictness). Use `{-# OPTIONS --safe --cubical-compatible #-}` with fatal warnings. No unchecked recursion, holes, checked postulates, full or erased imports or support dependencies from core. Strict is confined to declared measurement support. Review each role and reason after `python3 agda/caf3/gate.py propose`. Run `agda/caf2/run.sh roots` with each new core root relative to agda.
* Use focused checks first. On clean tracked sources run all eight parts of `CLEAP_AGDA_BASE=e246aad5c507151036597e348246ab60e8d795b5 agda/scripts/check.sh` before handoff. Verify discovery, inventory and trace. Give refusals the intended diagnostic, `-- expect:`, an explanation and a passing twin. Run mutations on disposable copies.
* Record the quantified statement, what is observed, source dependencies, smallest witness, runnable controls, commands, results and limits. Distinguish theorem, finite check, structural model and measurement. If composition fails, give a checked obstruction and the strongest useful corrected contract. No parallel replacement model without an explicit bridge to landed code.
* Reserve exclusive host time across streams for measurements. Validate outputs before timing. Use matched builds, forcing and inputs, fresh processes, a warm-up and seven interleaved measured rounds. Publish raw samples, median, spread, memory method and timeouts. Report timed work separately from instrumentation. No timing thresholds in CI.

## CA18A

**Identify each delivered occurrence.** Connect CA11J.RoundsCertified's actual `reads` to CA17A's complete labelled order for a fixed first limit and unit growth. For each valid position of any served prefix prove equality of the extracted branch word and the word at that position in the stable order. Relate branch words to derivations in the same tree. Derive value equality by projection. Explain which boundary data are required to continue the proof across two requests.

Test zero demand, tied prices below the initial limit, duplicates split across pages, an empty intervening round and a cut. Exchange two certificates for equal values and show which old observations pass and the new one fails. If the interface hides a needed index, identify the exact projection and exhibit a private refinement with a forgetful map. Do not require equality of proof objects.

## CA18B

**Derive a hint from a generated guard.** Pick one small landed generated family with an actual constraint, for example a bounded payment guard. Identify the lifting and the subtree at which the information is available. Derive a CA15E justification uniformly from syntax or its generated correctness theorem. Prove every success below that point entails the announced condition, then instantiate the pruning theorem for ordered answers at each fuel. Include at least one real refutation before reaching a leaf.

Exercise satisfiable, contradictory, cut-before-failure and undecided branches. Move a branch-local hint above a successful sibling as a negative control. Record work to discover and check hints and any second traversal for status. If the generated representation loses the guard, locate that loss and prove the bridge for the smallest recoverable generated fragment. Handwritten hints alone do not close the task.

## CA18C

**Turn a successful region into a refinable answer.** Translate CA15B partial Boolean decisions into a CA15D residual before projection. Prove both directions of row membership for the translated region and one subsequent restriction. Relate the list of tagged rows after refinement to expanding first and filtering. Specify a permutation if orders differ. Preserve alternative labels and account separately for failed and stopped regions.

Use a free hidden bit, a repeated lookup, contradictory refinement, a stop and two alternatives yielding the same visible result. Compare derivation count, tagged completion count and visible support on one example where they differ. Show the failure caused by merging tags before refinement. Restrict to a stated common context if necessary.

## CA18D

**Allow repeated and preset draws.** Extend the CA14C path specification privately. Draws still precede deterministic guards. Charge only distinct initially open keys and enumerate by first unseen key. Prove the budget split, order and inverse maps between successful paths and consistent full position rows. Keep duplicates in the position vector. Check whether conversion to ordinary lexicographic order on those vectors preserves the order.

Independently replay the [finite experiment](REVIEW-AGDA-THROUGH-621.md#a-check-on-extending-the-draw-theorem). Include an empty word, all preset, conflicting guard, reversed first occurrences and one unit short. Mutate the cost to word length and independently forget alias consistency. No solver readout or CA15A dependency.

## CA18E

**What may a cached round replay?** Use CA16C's full footprint result as a guide for one completed band of the landed waiting search. Include failed and open lookups. Specify tree identity, band limits, fuel and agreement on observations. Compare emitted labels and ordered deferred work. Rebase saved branch changes on the incoming decisions, retaining unrelated caller bindings. Prove equivalence for one further resume or exhibit the missing premise.

Construct callers agreeing on all current reads and differing on a key first inspected next round. Show why copying whole old environments or treating an unfinished footprint as final can fail. Include failure-only and empty-frontier controls. No shared cache or performance claim.

## CA18F

**Pause a compressed reopen.** Combine the landed CA17B microsteps with CA17D store correspondence privately. Relate the remaining waiting entries, those already transferred and the current store. Prove equal labelled replies and status at matched microstep budgets between the two store representations. Separately relate to the old atomic service using translated budgets and explicit initial later length.

Pause before, within and just after transfer. Test zero and many entries, duplicate values, shared prefixes and two successive requests. Reverse transfer order as a control. Demonstrate why equal numeric budgets across charging policies can disagree. State which inner operations remain unbounded.

## CA18G

**Measure sustained width.** Reproduce CA17C's four chains of length six and check the reported 217 and 55 visits before scaling. Generate a stem followed by branching and long parallel tails. Vary width and tail length independently. Compare Keep, restart and thresholds just below, at and above observed width. Check labelled outputs and status including success on the last tail. Detect a seed retaining the root with a deliberate retaining control.

Measure first reply, full run, regenerated visits, maximum waiting count, sampled live bytes and allocation separately. Include a narrow chain. Use CA17D's existing store variants as a separate comparison where available. Do not infer a combined implementation from separate measurements. Give a workload where the policy loses or a bounded statement of what was searched.

## CA18H

**Specify free extension for counting.** Formalise the three-child counterexample in the review against the exact CA15C laws. If other fields rule it out, identify which ones and separate the weaker claim. State a fibre equivalence over each parent, with both inverse laws and explicit equality. Instantiate for an actual Boolean row representation and derive the factor for a free bit using a duplicate-free finite enumeration. Explain how a constraint changes the allowed fibre.

Test collapsed extensions, an extra child, one forced bit and no allowed value. Distinguish rows from proof witnesses. Check whether hiding still preserves possibility when the count changes. No choice, global proof irrelevance or change to the shared signature.
