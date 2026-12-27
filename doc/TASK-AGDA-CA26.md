# CA26 and CAF13

[Review](REVIEW-AGDA-CA25.md) · [Handover](HANDOVER-AGDA.md)

## Dispatch

**Fifteen independent starts** on [main at #920](https://github.com/trbarbour/cleap/tree/aa683e364f5bcb4fb99c9f21cb377e7c0590e88b). Read this brief separately. Start A, B, D, F, H, K and CAF13 first if capacity is limited. C, E, G, I, J, L, M and N are independent too. [O–T](#after-landing) each require specific landed work. Claude chooses concurrency. Preserve all existing assignments, particularly #958, the CA25 owners and any CA23L work. The open review #927 supplies no build input.

- One worktree and build directory per study. For CA26A use only `agda/clients/CA26A/`, `agda/test/refused/CA26A/`, `agda/ca26a/`, `agda/caf3/inventory/CA26A.tsv`, `doc/reports/REPORT-CA26A.md` and `doc/trace/CA26A.md`. Substitute each code throughout. CAF13 owns only `agda/caf13/`, its report and trace. Use disposable copies for mutations.
- No pending study or sibling supplies code, expected answers, performance baselines or proof premises. Leave earlier studies, shared APIs, generator, format, policy, workflows, pin and coordinator files untouched. Use the [single queue](../CLAUDE.md#pull-request-integration) and [integration rules](CHECKS.md). Stagger full checks and reserve exclusive timing slots across streams.

## Acceptance

Connect proofs to the actual landed definitions. State coverage, initial decisions, fuel, order, multiplicity and status where relevant. Include a smallest negative control and a passing neighbour. If a conjecture fails, check the counterexample and prove the useful restriction. Record the base, file roles, commands, results, unresolved assumptions and CI-only checks.

Follow the [two audit classes](ARCHITECTURE.md#agda-audit-classes-and-strictness). Use safe Cubical-compatible checking with fatal warnings. No postulates, holes, unchecked recursion, primitive declarations, builtin bindings or provisional imports in audited code. Keep Strict in approved support. Import required builtins explicitly, including uses in dropped definitions. Inspect inventory proposals and actual import closures. Check refusal discovery and expected diagnostics. Run focused checks, `agda/caf2/run.sh roots` on new core roots relative to agda, the trace check and `CLEAP_AGDA_BASE=aa683e364f5bcb4fb99c9f21cb377e7c0590e88b agda/scripts/check.sh` on clean tracked sources. For later starts substitute the selected landed SHA.

For executable studies compare actual output with an independent model, inspect generated calls and count inner work with matched demand. Measure separately under normal optimisation, interleaving seven rounds after warm-up where practical. Report startup, request counts, median and range, allocation, live-data method, raw samples and timeouts. Distinguish formal bounds from compiled behaviour.

## CA26A

**Check the combined short-key proposal directly.** On CA19F, CA20F and CA23Q, construct a private offer for the [late example](REVIEW-AGDA-CA25.md#a-counterexample-even-with-sum-evidence). Recreate it from the source syntax. Compute replies with both evidence policies at solver budgets 2 and 3, fuel 1, and with both indexes enabled and disabled. Prove that permuting a distinct evidence list preserves the verdict on any fixed report. Check the known cut, the settled result and the change of skipped regions independently. No CA25A or B imports.

## CA26B

**Can an exhausted verdict disappear?** Use the landed hint and prune definitions to seek a checked example where CA19F knows exhausted and the shorter solver loses it. Try x + x = 0 with an unused earlier draw, a repeated key and budget and fuel 1. Vary the draw shapes, budget and order independently. State a sufficient condition excluding the loss. Require an Agda computation for any witness, a passing neighbour and agreement on settlement. Keep the search script and smallest reproducer.

## CA26C

**Bound the work of a quick verdict followed by settlement.** Over CA24M and CA23Q, instrument the traversals by sets or lists of tree addresses. Prove when visited and revisited skipped subtrees partition ordinary visits. Account separately for a cut, a decisive price test and short-circuiting settlement. Include a witness against unconditional equality and match generated entries on small trees. Do not build a new handle or modify CA19F.

## CA26D

**Count only distinct extensions of one block.** Combine CA19B.Told and CA24K's projection on a selection of block positions. Prove the cardinality of the image of consistent winning rows without listing them. Distinguish external multiplicity from distinct tuples. Include contradiction, empty selection, repeated keys, hidden equalities, complements and a free unselected bit. Compare with exhaustive deduplication on small blocks and count solver starts. No CA25D dependency.

## CA26E

**Avoid pairwise repetition constraints.** Replace CA19B.Told's repeated-key equalities in a private solver input with one link to a representative for each later occurrence. Prove equivalent models, then compare the actual ordered rows. Preserve presets and show why dropping all repeated-key constraints fails. Instrument comparisons and constraints separately on one repeated key, all distinct keys and interleaved groups. Include the cost of finding representatives.

## CA26F

**Page the winners of a single block in request order.** Use CA19B's solved conditions and CA24K's free classes to propose a private rank and unrank operation on total assignments under coverage. Branch on the first occurrence of a still-free signed class in request order. Account for requested keys outside the block. Prove both inverse laws and agreement with small explicitly filtered tables. Include a complemented class, duplicate names, an impossible block and an out-of-range rank. Start with the final count, without fuel or general trees.

## CA26G

**Find newly settled rows without a second full table.** For CA24L at fuel f and f+g, identify request positions whose fate changes from halted to won or lost. Prove a sparse update specification, with enough information to reconstruct the new fates. Distinguish a longer halted route from a settled fate. Compare skipping whole unchanged subtrees with filtering both tables. Test opposing draw orders, no progress, repeated keys and a single late winner.

## CA26H

**A separate budget for ordinary page work.** Starting from CA24O's funded opening, bound total newly executed page transitions separately from replay. Specify what happens when the remaining allowance is smaller than the request. Prove both conservation equations and agreement with the original client on fully funded schedules. Test early satisfaction, zero demand, moves, failed opening and exhaustion on the final unit. Keep a service refusal separate from a search cut. No CA25 dependencies.

## CA26I

**Recover a checkpoint by probing an answer count.** For a fixed reachable CA11J session, prove monotonicity of the length of the first k answers as transition allowance grows. Use it to locate the earliest transition giving answer k by bounded binary search without observing costs. Prove minimality, absence within the limit and a probe bound. Handle k = 0, duplicates, a long silent gap and the last answer before exhaustion. Count actual replay work versus a retained session. Do not use equality of pages as a monotone test.

## CA26J

**Build hard probes from actual searches.** Using CA24C, construct a family of reachable pairs in which a yield moves across one silent step while the larger pages agree. Specify which budgets and answer quotas distinguish them. Prove reachability for a growing family or characterise the obstruction imposed by the transition rules. Check both stores, varying the location of the difference and final status. Avoid arbitrary fabricated session records.

## CA26K

**Test the minimum state for fuel increments.** Use CA24G's generated change. Exhibit two states of one query with equal answer counts and different next replies to the same fuel grant. Then prove sufficiency of the count with an absolute next limit and an invariant covering exactly the delivered prefix. Include a status-only change and a partially read prefix. Distinguish the minimum state for a delta from what must be known to validate it. No CA25M import.

## CA26L

**Extend the generated source bridge.** Using the landed source language and draw prices, build a certified two-denomination offer with both coefficients above one, such as 2x + 3y = t. Prove membership, ordered bounded solutions and status against the actual generated query. Include the price tie at target 9 with both bounds 3, and a control that changes draw order. Use existing generation commands with private output. If syntax blocks this, give the smallest rejected source and a checked hand-written bridge. Do not edit the registry.

## CA26M

**Predict useful record sharing from source evidence.** On CA21N, CA22N and CA24N, derive a conservative source criterion for an initial shared draw followed by independent left choices. State what it predicts about reuse, including the environment and the fuel required to reach two successes. Show why shared keys alone are insufficient. Compare captured, triangle, early and late shared draws with actual record counts. Charge classification separately. Leave the continuation and runtime dispatch alone.

## CA26N

**Stop before building an oversized record.** Give CA24N's scoped product a private construction allowance measured in record entries. On reaching the bound, fall back without exposing any tentative pair. Prove ordered outputs, decisions, remaining fuel and status even when the limit is zero. Charge abandoned work. Measure first and complete demand with no reuse, extensive reuse and one record larger than the allowance. An entry count is not a byte bound.

## CAF13

**Establish a memory baseline for the three study jobs.** Use landed #847's routing and CAF11's current-pin comparisons in a disposable checkout. Verify exactly-once assignment and profile the largest roots serially before bounded parallel runs. Compare predicted heap with measured process and aggregate resident memory. Include a terminated worker and a genuine failing root. Preserve the failure evidence, distinguish cancellation from resource shortage, and record retry and queue costs separately where observable. No hosted jobs, pin changes, gate edits or CAF12 import.

## After landing

For each task verify the specified files, reports and positive and negative controls on main, including exact batch members. Record the selected commit and reconcile changes from the reviewed heads before starting. No task depends on a CA26 sibling. None authorises changing the shared interface.

### CA26O

After **CA25A and B**, prove information preservation for the repaired solver with sum evidence against CA19F. Establish soundness for its actual skipped regions, including the empty sum. Compare exact and improved replies separately. Measure the cost of recovering the first key and of both indexes.

### CA26P

After **CA25C and #958**, build a private handle for the approved same-key client. Prove agreement for every sequence of quick and final demands, retaining the original quick verdict after settlement. Test final-first memory, wrong input and repeated settlement. Count report constructions in the compiled client.

### CA26Q

After **CA25I, J and T**, combine bounded replay across openings with the answer-free walk and guarded moves. Specify whether an accepted move reserves credit. Test one opening spending another's available credit, and either prove the reservation invariant or exhibit the weaker promise. Bound active slots and commands separately.

### CA26R

After **CA25N, O and P**, combine a global and per-test inspection allowance with scoped records in the continuation client. Compare unlimited waiting, a finite threshold and plain streaming. Prove the first-visible guarantee only where justified. Measure skipped preparation, record size and failed continuations.

### CA26S

After **CA25L and M**, formalise [the interior count](REVIEW-AGDA-CA25.md#counting-without-walking-the-line) using the enumerator's own step and gain. Prove ordered updates for rising and falling prices and handle equal coefficients separately. Cover empty, singleton, tied and non-coprime cases. Measure initial search separately from later grants.

### CA26T

After **CA25D, E and F**, compare direct block counts to feasible-prefix counts for the actual covered rows. Prove equal fibre size among feasible prefixes for conjunctions of bit equalities and disequalities, or give a counterexample. Use the result to skip prefixes in selection. Include external weights, impossible prefixes and a disjunction where uniformity fails.
