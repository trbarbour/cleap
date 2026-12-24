# Lean review after #437 · through #451

24 December 2026 · [Reviewed tree](https://github.com/trbarbour/cleap/tree/13da230ec2a699225f8abf48038cd8f566b4593b) · [Assignments](TASK-LEAN-AFTER-451.md) · [Coordination](STREAMS.md#lean-work-after-rep1)

**Accept the four implementation reports within their stated boundaries.** Use REP3 to extend the proof command to known pairs. Give the largest solver opportunity, requested values, its own experiment now. Keep the current production table, G3 exception, public observations, Lean 4.36.0, L13 and D29 unchanged. Nine threads can start from this tree. No thread needs another's unpublished code.

I compared the reports with the Lean definitions, tests, measurement code and integration records. I verified successful GitHub CI including `all green` on the merged heads of [#443](https://github.com/trbarbour/cleap/pull/443), [#445](https://github.com/trbarbour/cleap/pull/445), [#446](https://github.com/trbarbour/cleap/pull/446) and [#447](https://github.com/trbarbour/cleap/pull/447). This is a source and evidence review. I did not rebuild Lean, rerun the solver corpus or independently time the kernel. Counts in the reports are branch snapshots.

## 1. What the representation theorems buy us

[REP2](reports/REPORT-REP2.md) gives a useful division of labour. [program_alike](../Cleap/Bridge/REP2Alike.lean) relates the two translations by induction. [#logic_follows](../Cleap/Bridge/REP2Follows.lean) can then check the actual closed lift against the owner translation with a variable level. Each successful theorem covers every level at the root supply, for the **supplied** closed C6 term and specified output observer. The general theorem handles more syntax than the command. The bounded search for a difference (level 2, six decisions) and diagnostic walk (100 constructors) cannot turn failure to prove into a refutation.

There are three independent questions.

| Question | Evidence | Remaining gap |
| --- | --- | --- |
| Does the lift follow this term? | The kernel checks the per-query proof. A certified difference gives a genuine negative. | A shape mismatch can leave a true comparison undecided. |
| Is this the term the author wrote? | Relabelling `p5` leaves both `gTwo` proofs possible. A separately fixed first place distinguishes 1 from 2. | A place map read back from the candidate agrees with its own mistake. Repeated labels can be legitimate when code runs twice. |
| Can a client replace one pair by the other? | [REP3](reports/REPORT-REP3.md) proves a rule for consumers that inspect the constructor. | Agreement depends on the demand the client makes. |

For example, observing all of `(coin, false)` and of a choice between `(false, false)` and `(true, false)` can give identical histories. Asking for the second field yields one answer without a decision in the first program and two answers with different decisions in the second. **Do not teach the command a distribution equality to get past this example.** The whole-result comparison may succeed while such a rewrite under projection is unsound.

[REP3Demand](../Cleap/Bridge/REP3Demand.lean) gives a more precise design than one universal equality. `AlikePair` compares every branch structurally. For its four constructors, induction should give knownness on both sides and `Exposes` at each map with the original field relations. Weaken those relations by `Alike.inStep` when only field observations matter. This direction lets REP6 reuse both developments. A converse would need information about branches a map never selects.

At a fixed map, under the four `Follow` hypotheses and `KnownRef`, `exposes_iff` characterises `Exposes` with `Fields` by two projections and a constructor test whose continuation returns false. Even the whole pair plus the projections misses the diagonal control. Conversely a single projection may need less than full exposure. Keep the constructor test distinct from simply returning false without demanding the pair. Neither a context theorem nor definability of this test in C6 follows automatically. REP5 must address both.

Accept the matcher proposal for a single pair elimination. Prove `Reads` for the actual generated function at zero and successor and discharge the continuation premise at the same map. For holes, an open projection can narrow where the generated matcher cuts at zero. Preserve that refusal. For runs, `search_sameRun` transports steps on reached maps to ordered related answers with the same decisions, flags and node counts at every budget. It cannot manufacture the step premise from agreement of final values.

Keep the proof-registration optimisation separate. REP2's two small command proofs have 35 nodes each. On the repeated-binding family at 8, 10 and 12 bindings the command took 0.6, 1.6 and 6.4 seconds while kernel times were 22, 21 and 25 milliseconds. The generator itself reached 18.6 seconds. This justifies profiling both paths before changing a shared check. The missing nested-product key lemmas recorded for `gWhole` remain a separate audit coverage gap. Keep the pin visible.

## 2. Solver decisions

[M13](reports/REPORT-M13.md) separates three places where a proof can be missing. A proposer may miss an existing certificate, a rule may lack the requested equation, or a contradiction may depend on a branch. Prioritise in that order for reuse of infrastructure, and start the first two in parallel.

| Proposal | Recommendation and evidence |
| --- | --- |
| P1 · bounded elimination | Prototype after a failed checked pair search. On A–C the 913 successes include 719 by pairs, a gain of 194. On E there are 101 pair successes missed by limited elimination. Keep both. Return to Tim before changing `freeN`. |
| P2 · requested values | Highest measured benefit. Prototype a single checked root sum for a total requested value. Of 100,000 requests, 1,763 were open initially. After 720 and 143 recoveries, 900 remained. One sum closed 840 (only 120 by pairs), cases closed two, eleven yielded answers and 47 remained open. These are requests for 0 and 3 on this corpus. |
| P3 · cases | Keep [M13Sum](../Cleap/Bridge/M13Sum.lean) experimental. After the stronger root baseline on 50,000 systems, the single added refutation needed only a raised root. Pruning branches also freed enough budget to find five witnesses. On E, 34 of 52 added refutations used splits, yet 35 of 52 have a root sum in principle. Separate the cost of the elimination limit from the need for branching. The constructed `halves` family demonstrates expressiveness. Require a real client before adding a tree format. Isolate the cheaper raised-root idea in F3. |
| P4 · cycle order | Retain the existing order. A timing win on selected trials does not establish a better default. |
| P5 · user guidance | Recommend enabling `freeN` alongside `guardsClash` when checked linear combinations are useful. The 719 extra results are measured on A–C. No automatic enablement or general performance guarantee. |

**A first success and an early return are different requirements.** In [AbsPropose](../Cleap/Bridge/AbsPropose.lean), `Proposer.orElse` appends two lists. This supports a proof about which certificate `firstOk` returns. In strict evaluation it can incur the cost of constructing the second list even on a pair hit. Branch on the checked result before running elimination. Also, preserving the first certificate inside one rule need not preserve a later rule's old success if the enhanced rule now succeeds earlier. Measure both levels. The [measurement](../scripts/m13/Measure.lean) compares separate table checkers. Its limit on positive times negative rows at each pivot leaves cumulative work and coefficient sizes unbounded by that number. E:338 is a resource regression test. Never reproduce the unlimited run.

For P2, `pinned` permits 0 while the requested 1 makes the guards imply `2 ≤ 1`. An exclusion for that value cannot close the system. Keep the `Total v` premise of `valueSumTree_excl` and rebuild the rows from the exact request. The external search helps diagnose gaps. It supplies no Lean proof. Of the 111 residual A–C systems, 107 reportedly have solutions and four only fractional ones. More linear refutations alone cannot recover those 107 witnesses.

## 3. G3 and the remaining trust

Accept [V29](reports/REPORT-V29.md) for the current filter class. [V29Write](../Cleap/Bridge/V29Write.lean) supplies the six other level arms and both fuel arms alongside V27's call arm and V28's matcher. [PairTarget](../Cleap/Meta/PairTarget.lean) requires the level and fuel functions, checks uniqueness, follows references, inserts the call arm at the unique site-bearing alternative and compares the functions by scrutinee and constructor. Keep the older checks for diagnostics. Conservative refusals for a wildcard or spelling change are acceptable.

The inclusion argument in §4 is persuasive for the compared shapes. [V29Tests](../Cleap/Bridge/V29Tests.lean) instantiates the direct equation comparison at `List.filter.G` and `List.filter.L`. That test alone does not quantify over every admissible type spelling or unit. In particular the fuel writer infers its expected type from the candidate's own `L`. Treat class types, dispatch and naming, the obligation statement, unfolding and reading, writers and comparison as trusted. V30 should test this boundary before any further subtraction from the trust list. The [registry](../Cleap/Bridge/V24Checker.lean) still has one class. Require a whole-unit writer, a run-counting semantics and a fresh inclusion argument before admitting another. G3 occurrence counts and C6 demanded decisions answer different questions.

## 4. Parallel work and integration

[The joint Agda review](REVIEW-CA8-CAF1.md) supplies useful controls. Use CA9A's distinguishing observations, CA9B's lookup laws and CA9C's compatible partial decisions in Lean. A compatible union accounts for shared choices. It does not determine evaluation order, exhaustion or the cost of a search round. Keep the host proofs independent. This review makes no Agda adoption decision.

[Round 3.16](integration/merge-log.md) missed the 45-minute target on seven of thirteen first-readiness measurements. Median wait for the front was 17.5 minutes, with a maximum of 63. Keep parallel development and one integrator. Review completed proofs as they arrive. Do not hold a finished thread for its siblings or refresh the entire queue. Regenerate sorted inventories on the selected combined tree even after a clean merge, as #446 showed.

Keep the early build rule of #438–439 and the split Agda check of #449. Reusing build inputs still leaves a verdict on the selected change. Decline cross-tree verdict reuse for now. The estimated seven minutes on #448 justify collecting more examples with exact inputs, policy, toolchain and workflow identity before asking Tim for an exception. Keep existing batching eligibility and green gates. Record queue wait separately from compilation in the next round.

**Decisions reserved for Tim.** Whether the measured changes warrant changing `freeN` or adding a certificate to `valueClash`, any wider G3 exception or change to trusted checks, and any relaxation of CI. None is needed to begin the [nine assignments](TASK-LEAN-AFTER-451.md).
