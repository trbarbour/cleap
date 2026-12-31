# CA37 and CAF24

[Review](REVIEW-AGDA-CA36.md) · [Handover](HANDOVER-AGDA.md)

## Dispatch

**Seventeen independent starts** on [main through #1632](https://github.com/trbarbour/cleap/tree/d9903a84b871aaf2d4d1d959928b16f54725d6b1). Prioritise E, F, A, D, I, K, G, and CAF24. B, C, H, J, L, M, N, O and P may proceed alongside them. [Q–T](#after-landing) require named results. Read the brief separately from the implementation base. Check branches and local assignments including CA23L. Claude chooses concurrency. No stacked PRs.

**Keep [CAU1](TASK-AGDA-CAU1.md) assigned.** Take Tim’s first obstacle first. Otherwise add a short recovery exercise to the [guide](GETTING-STARTED-AGDA.md) on its existing pinned source. Save twice, reopen the older text to demonstrate a duplicate, restore the newest successful text, try one fewer call than the cumulative number and recover. Explain the case of no new page. Test each block twice, including a shell restart. Keep step 10 in its own checkout. Record commands, expected output, guest coverage and timing in the CAU1 report. Own only that report and guide.

All numbered work stays private. Use the [report links](REVIEW-AGDA-CA36.md) and landed sources.

- One worktree and build directory per study. For CA37A use only `agda/clients/CA37A/`, `agda/test/refused/CA37A/`, `agda/ca37a/`, `agda/caf3/inventory/CA37A.tsv`, `doc/reports/REPORT-CA37A.md` and `doc/trace/CA37A.md`. Substitute each code throughout. CAF24 owns only `agda/caf24/`, its report and trace. Use disposable copies for mutations.
- No pending study or sibling supplies code, expected answers, performance baselines or proof premises. Leave earlier studies, shared APIs, generator, format, policy, workflows, pin and coordinator files untouched. Use the [single queue](../CLAUDE.md#pull-request-integration) and [integration rules](CHECKS.md). Stagger full checks and reserve exclusive timing slots across streams.

## Acceptance

Connect proofs to the actual landed definitions. State coverage, initial decisions, fuel, order, multiplicity and status where relevant. Include a smallest negative control and a passing neighbour. If a conjecture fails, check the counterexample and prove the useful restriction. Record the base, file roles, commands, results, unresolved assumptions and CI-only checks.

Follow the [two audit classes](ARCHITECTURE.md#agda-audit-classes-and-strictness). Use safe Cubical-compatible checking with fatal warnings. No postulates, holes, unchecked recursion, primitive declarations, builtin bindings or provisional imports in audited code. Keep Strict in approved support. Import required builtins explicitly, including uses in dropped definitions. Inspect inventory proposals and actual import closures. Check refusal discovery and expected diagnostics. Run focused checks, `agda/caf2/run.sh roots` on new core roots relative to agda, the trace check and `CLEAP_AGDA_BASE=d9903a84b871aaf2d4d1d959928b16f54725d6b1 agda/scripts/check.sh` on clean tracked sources. For later starts substitute the selected landed SHA.

For executable studies compare actual output with an independent model, inspect generated calls and count inner work with matched demand. Measure separately under normal optimisation, interleaving seven rounds after warm-up where practical. Measure peak live data separately with frequent full collections, including a sample near the end. Report startup, request counts, median and range, allocation, live-data method, raw samples and timeouts. Distinguish formal bounds from compiled behaviour.

Keep costly closed proofs in separate leaf modules included in the core audit and the study’s roots. Verify that the intended check still runs by breaking a copy. No change to production defaults, shared formats, pins, trust rules or external communications.

## CA37A

**Reduce selection work.** Replace repeated comparisons in CA36A’s use of `names?` with a finite representation of admissible (x,y) pairs. Share computation across candidate deletions. Preserve names first, the old tie break, duplicate handling, the exact selected route and refusal evidence. Compare actual CA36Q replies at low fuel. Measure selection alone at bounds 10, 20, 30 and 40, peak residency, allocation and a batch of targets. Include sparse exclusions and contradictory requests. Stop safely before memory exhaustion.

## CA37B

**Execute the broader decision.** Turn CA36A.Wider’s positive answer into a runnable plan with a condition for the remaining names. Preserve all CA36Q successes by trying that route first. Prove soundness against the requested rows, refusal for the precise broader class and status against the selected ordinary search. Include y ≠ 1 at bound 2, two requests of the same meaning and a cut. Avoid promising identical fuel behaviour across different presentations without a proof.

## CA37C

**Two depth answers on a chain.** Extend CA36C’s decision to at most two compatible new answers. Bound the relevant depths and prove completeness within that class. Test inconsistent answers at the same depth, unreachable depths and a request separating one answer from two if one exists. Otherwise prove why no such separation occurs on the studied domain. Compare against all small loop outcomes, including repeated rows where possible.

## CA37D

**Independent probes for separate regions.** Use CA36D’s proved separation to continue when one region names four and another could still close. Keep a global budget and payment ledger. Recompute membership on a split and transfer credit explicitly. Prove safety and no repeat payment across turns. Compare a fair rotation with finishing the smallest region first on twelve regions, one blocked region and a late bridge. Report information gained per probe and elapsed time.

## CA37E

**What five named blocks imply.** Reproduce the [chain and family 311](REVIEW-AGDA-CA36.md#a-named-five-is-a-question). Prove both chain variants against CA36E’s actual verdict, all proper counts and the union. Rerun CA36R’s held-out generator with row witnesses. Separate the reported group, existence of any true overlap and failure of the formula, before and after the ordinary client. Cross-tabulate the 906. Check the 1,224 weighted cases separately. Record a precise erratum for REPORT-CA36R and its trace in the new report. Keep old files unchanged.

## CA37F

**A cheap sufficient test for a common row.** Prove the [anchor inequality](REVIEW-AGDA-CA36.md#detect-common-rows-before-paying-for-fours) constructively, including the excess bound. Use known pair and triple entries first. Compare single, pair and triple anchors, early stopping and full scanning. No new solves in the first comparison. An unknown entry cannot justify a positive result. Include equality, repeated images at distinct positions and a true overlap missed by the bound. Check the review’s counts independently. Measure reads and avoided fourth solves on actual unresolved inputs. Quantify the interval information forfeited by stopping.

## CA37G

**Budget direct counting.** Give CA36R’s empty-intersection pruning a private verified implementation. Partition the remaining work so a proved empty join drops every extension. Prove exactness at completion, sound bounds on exhaustion and explicit accounting for failed joins and resumed work. Use natural-number identities that justify each subtraction. Check repeated blocks, an empty image, all overlapping, twelve separate rings and long hidden chains. Cap time and memory. Compare actual demand with the ordinary route and the unproved reference.

## CA37H

**Control delayed regional work.** On CA36S.Joining compare a strict update, periodic forcing and the current lazy route. Prove agreement at every requested observation, including after a split, with no additional solves. Keep the externally requested observations fixed in benchmarks. Measure end-only, every solve and geometric intervals under matched demand. Separate heap trials from time trials. Keep Strict confined to authorised executable support.

## CA37I

**Migrate and roll back layouts.** Build an application-level adapter for one landed client using CA36I and CA36T unchanged. Model untagged, tagged and refusal policies across three versions. Prove when returning to a legacy renderer preserves an accumulated display. Demonstrate that stripping the tag alone can be unsafe. Try old texts of unknown layout, a failed intermediate process, equal fields that hide a swap and a later unequal pair. Deliver a compatibility table and a minimal adoption proposal, with no shared interface edits.

## CA37J

**Keep the latest successful continuation.** Model one local owner that retains the latest text and cumulative call requirement. Prove that its successful commands form a CA36J history. A refusal leaves state usable. Include a page with no rows, a call that returns no page, stale input, and the same transition number twice. Show which mistakes a stateless reader cannot detect. Compare the owner’s state and replay cost with manual retention. Exclude crash recovery from the guarantee.

## CA37K

**Remember useful upper-bound plans.** Retain the previous CA36K choice per block and evaluate it beside the new greedy choice on the current ledger. Compare with retaining just the best numerical bound. Prove the precise non-widening property for fixed pairs and separate what happens on a new pair. Reproduce 15 versus 15–16 and the missed intermediate look. A plan never observed cannot simply be recalled. Compare batches and single payments on held-out families, including memory costs.

## CA37L

**Prove the regional partition is maximal.** Connect CA36D’s computed components to paths of pairs that have not been proved empty. Prove every path stays inside a component and any two members in it are connected, or give a concrete obstruction. Show what a new zero can split and which other regions stay unchanged. Include unknown pairs, an isolated block, repeated positions and the empty family. Keep graph connectivity distinct from actual semantic overlap.

## CA37M

**Which endings fit a replay prefix?** For CA36M’s transition model characterise feasible end positions from an observed prefix and status. Start with no decisions and finite trees. Construct witnesses or a finite refutation under an explicit bound. Include the impossible two-transition end, an immediate answer and a cut. Separate a genuine observed end from a guessed one. Show how the feasible set affects the least safe replay credit.

## CA37N

**Remove repeated walks in resolution.** Index the available places for CA36N’s reply phase. Prove agreement with its strict reader on every request, including refusal priority when several faults occur. Compare counts of reference steps, activation of unused entries and allocation with late misses, reversed references and heavy repetition. Report the crossover against the current reader. Keep version 3 private.

## CA37O

**Bound numeric work in a policy.** Extend CA36O’s private interpreter with an explicit maximum numeral size and an accounting model for comparisons and arithmetic. Check before constructing oversized values. Distinguish numeric refusal, undecided and a real zero grant. Prove preservation with sufficient limits and prefix safety otherwise. Include a large input, a small input that grows, a last policy call and a one-step shortfall. State what parsing and the page producer can still cost.

## CA37P

**A caller with targets and initial answers.** Exercise CA36P with one source-level workload where the caller actually supplies both. Compare supplied numeral, computed expression and a choice settled by decisions. Test whether evidence after the decisions justifies a new private route. Prove the required key and outcome laws or retain the fallback. Compare generated calls and full costs, including building evidence. Give Tim the smallest useful interface and a reason to defer if the example needs none.

## CAF24

**Observe the landed CI configuration.** Record actual three-share roots and fourteen-job study runs from #1632 onward. Separate queue delay, setup, slowest job, total machine time and reruns. Compare to CAF23’s replay, stratifying overlapping runs. Check for 3,600 files or any 1,600 s job. If observations are scarce, report the sample and uncertainty. Exercise missing, duplicate and stale share evidence and I48’s oversized diagnostic in disposable copies. Recommend one measured response if needed. No live CI edits.

## After landing

Start on fresh main containing the specified results. Inspect actual statements and failed conjectures before composing. Respect the same paths and acceptance checks. Restrict the follow-up to proved domains if needed.

- **CA37Q after A and B.** Combine affordable selection with the wider caller. Compare ordinary, target-only and full pruning on unseen workloads. Choose an explicit strategy before running each search. Preserve earlier successes and show both selection and total costs.
- **CA37R after E, F and G.** Use positive witnesses to avoid futile exactness checks, retain useful bounds and try the separately budgeted direct counter on unresolved regions. A named five alone never proves overlap. Compare the chain pair, family 311 and the held-out set. Preserve credit and avoid duplicate work.
- **CA37S after D, H and L.** Maintain independent regional queues across a proved split. Intersect every published interval with the previous one. Prove safety, fairness under stated credit assumptions and agreement with fresh checks at the same ledger. Compare delayed work and lost interim information.
- **CA37T after I and J.** Compose the layout migration with the local owner. Prove one reading across successful stops and unchanged state on failed migration. Test a stale but valid text, rollback to a different renderer and recovery without duplicated rows in separate processes.
