# CA28 and CAF15

[Review](REVIEW-AGDA-CA27.md) · [Handover](HANDOVER-AGDA.md)

## Dispatch

**Fifteen independent starts** on [main at #1021](https://github.com/trbarbour/cleap/tree/6e98e1c3dd945540de99df884d82dddcf21c889b). Read these instructions separately from the build tree. Prioritise A, D, F, H, I, M and CAF15. B, C, E, G, J, K, L and N are independent too. [O–T](#after-landing) wait for specific landings.

Check local worktrees and open branches first. Claude chooses concurrency. Preserve earlier owners including CA23L, CA27D/E/N, the [CA27 follow-ups](TASK-AGDA-CA27.md#after-landing), #1006 and #1026. Recheck [CA26R and T](TASK-AGDA-CA26.md#after-landing) with their owners now that #1021 has landed. CA26P still requires CA25C. Avoid shared edits even when testing adoption.

- One worktree and build directory per study. For CA28A use only `agda/clients/CA28A/`, `agda/test/refused/CA28A/`, `agda/ca28a/`, `agda/caf3/inventory/CA28A.tsv`, `doc/reports/REPORT-CA28A.md` and `doc/trace/CA28A.md`. Substitute each code throughout. CAF15 owns only `agda/caf15/`, its report and trace. Use disposable copies for mutations.
- No pending study or sibling supplies code, expected answers, performance baselines or proof premises. Leave earlier studies, shared APIs, generator, format, policy, workflows, pin and coordinator files untouched. Use the [single queue](../CLAUDE.md#pull-request-integration) and [integration rules](CHECKS.md). Stagger full checks and reserve exclusive timing slots across streams.

## Acceptance

Connect proofs to the actual landed definitions. State coverage, initial decisions, fuel, order, multiplicity and status where relevant. Include a smallest negative control and a passing neighbour. If a conjecture fails, check the counterexample and prove the useful restriction. Record the base, file roles, commands, results, unresolved assumptions and CI-only checks.

Follow the [two audit classes](ARCHITECTURE.md#agda-audit-classes-and-strictness). Use safe Cubical-compatible checking with fatal warnings. No postulates, holes, unchecked recursion, primitive declarations, builtin bindings or provisional imports in audited code. Keep Strict in approved support. Import required builtins explicitly, including uses in dropped definitions. Inspect inventory proposals and actual import closures. Check refusal discovery and expected diagnostics. Run focused checks, `agda/caf2/run.sh roots` on new core roots relative to agda, the trace check and `CLEAP_AGDA_BASE=6e98e1c3dd945540de99df884d82dddcf21c889b agda/scripts/check.sh` on clean tracked sources. For later starts substitute the selected landed SHA.

For executable studies compare actual output with an independent model, inspect generated calls and count inner work with matched demand. Measure separately under normal optimisation, interleaving seven rounds after warm-up where practical. Report startup, request counts, median and range, allocation, live-data method, raw samples and timeouts. Distinguish formal bounds from compiled behaviour.

## CA28A

Use CA19A.Compile.added unchanged in a private CA19B adapter. Derive acceptance via added-test and Told's consistency specification. Carry equality through the actual ordered block reader including earlier decisions, route, price and status. Test a repeated decided key, opposite guard and a distinct-key request. Identify clients that inspect stores or unfold definitions. Compare conditions, allocations and elapsed time with CA19B. Leave indexing to CA27D.

## CA28B

Over CA19F and CA25A find the first solver budget at which a **fixed** query and fuel lose a known quick status. Seek a computable upper limit from the finite hint lists after which no check changes. Prove stability above it or give an obstruction. Use a bounded linear scan as reference. Any faster search must justify its predicate on landed code. Test no loss, a boundary loss and a switch of key order.

## CA28C

For CA20F construct a certificate that a particular earlier decision hides an open key on every continuation of one independent upTo draw. Compute the exact remaining worst path price on that draw from the first selected value and skipped positions. Prove it against ordinary search, including an earlier decision to continue. Show why charging every syntactically open key can overestimate. Keep other draws and the enclosing test out of the claim.

## CA28D

Fuse CA26G's further and updates. Prove both projections equal their landed counterparts across a sequence of fuel increases. Preserve route-only changes separately. Count actual invocations of the continuation when either or both projections are demanded. Test unchanged fuel, a longer halt and a wide request where compact new ends should be consumed without expanding rows.

## CA28E

Give CA26F's block page a cursor advancing the free digits in request order. Establish a suffix invariant, including sign changes and repeated positions, then prove concatenated pages equal one fresh page at the combined length. Exercise the impossible block, zero digits, a carry across all digits and a start beyond the last row. Charge the initial solve once and count digit changes separately from materialising rows.

## CA28F

Give CA25D's stopped splits a separate, explicit inspection allowance. Spend one unit to open one previously uninspected split and partition compatible assignments by its decision. Preserve the original search fuel, answers and status. Prove interval containment and monotone narrowing along a fixed inspection schedule. Compare zero allowance, a root with two contradictory leaves, a repeated decided split and a deep unbalanced plan. Account for block solves separately. Leave feasible-prefix selection to CA26T.

## CA28G

Implement a private replacement for CA15B's twice^ using one recursive result and addition. Prove equality for every exponent and exercise it inside CA24K's count. Compare checker normalisation and compiled execution independently, with a timeout and no giant expanded literals committed. Test zero, a contradictory block and many unconstrained names. Inspect code to determine whether the recursive call is shared.

## CA28H

Isolate CA25F's repeated membership and counting costs without caching any prior request. Compare four fresh selectors using original versus premarked requested positions and original versus CA23P-style initial counting. Prove equality including misses, earlier decisions and skipped names. Hold the successful path list and demand fixed. Include matched and crossed orders. Report scans, marks, allocation and startup separately.

## CA28I

Over landed CA26H, design an opening in which speculative pages may be vetoed after inspection. Keep the pre-page checkpoint on veto and deduct the actual new transitions attempted. Prove a global work bound and exact resume after any veto sequence. Include a veto after a yield, exact quota, zero remaining and a vetoed final page. Use a private Boolean admission function. No wire format or pending Saved interface.

## CA28J

Use CA11J and CA24C to determine how a first limit of zero changes the earliest **isolated** page difference between fresh searches. Derive the first two transitions for every root form, check quota three and construct a sharp example or correct the conjecture. Vary both stores, test a leaf against a suspended choice and separate cost from completion. No arbitrary-snapshot premise.

## CA28K

For CA25M derive a stateless check of one untrusted returned row at a claimed absolute rank and fuel using the arithmetic line. Prove agreement with generated change at that rank. Reject a feasible row at the wrong rank, an unaffordable row and a duplicate replacing its neighbour. Explain what a complete contiguous range and status check still requires. No transport or protocol changes.

## CA28L

For CA25L's two positive worths, compute the least fuel that delivers at least k solutions without walking the line. Use endpoint prices and an arithmetic interior progression. Prove minimality and impossibility, including k=0, equal worths, reversed order, ties and non-coprime steps. Test against the actual generated list of line points. Charge preparation separately and distinguish the last delivery from exhaustion.

## CA28M

Give CA25P's scoped continuation a separate **construction work** budget. Charge each visited node even in empty or abandoned records. Stop before the first unaffordable visit and fall back from the unchanged starting point. Prove exact observations and bound total preparation for the whole invocation. Show an expensive empty record and repeated failed continuations. Keep CA26R's inspection and first-visible rules separate.

## CA28N

Use CA25O to derive a bound on work before the first externally visible answer for a restricted continuation class. Require a constructive bound per rejected pair and a bound on how many can precede success. Include upstream search work explicitly. Show why a preparation-free prefix alone cannot bound latency, and test no successes, immediate success and a long failing prefix. Avoid changing any scoped-product policy.

## CAF15

Build an offline scheduling comparison on #1021 using the landed study discovery functions. Compare round-robin against a deterministic assignment by decreasing estimated duration with a penalty for co-locating high-memory groups. Use landed measurements with provenance and labelled synthetic fixtures. Give unseen groups an explicit fallback and preserve unknown memory. Check one assignment per file, stability under insertions, a slow outlier and missing or cancelled runs. Report total runner seconds including setup, critical path and concurrent peaks under three and five jobs. No workflow, API call or live CI experiment.

## After landing

Use one main SHA containing every named dependency. Check exact batch membership, reports, declarations and positive and negative controls. Reconcile changes from the reviewed heads. No CA28 sibling supplies a premise.

### CA28O

After **CA27B and C**, implement the chain-specific sum-evidence verdict. Convert unknown to cut only under the route certificate and prove exact ordinary status and answers for every budget. Refuse an unsupported dependent bound and a preset that blocks the required path. Compare work with settlement and zero budget.

### CA28P

After **CA27F**, count the distinct union of three aligned projections via pair and triple intersections. Use a subtraction-free identity and justify each overlap term constructively. Check coincident images, pairwise nonempty intersections with empty triple where realisable, and a hidden-name collision. Measure joint sizes before generalising.

### CA28Q

After **CA27G and H**, bound retained selection places over a fork tree of requests. Reject out-of-range ranks before descent and cap growth by falling back to fresh selection. Prove replies unchanged under arbitrary branching and eviction. Report logical retained places and physical sharing separately. Test a cold fan and repeated invalid ranks.

### CA28R

After **CA27I, CA26H and #1026**, combine output room and ordinary work over the offered funded API. Prove a withheld page preserves delivery but consumes attempted work. Include checkpoint size changes, a declined move, refusal framing and repeated retries. Measure peak live data on small and large pages. Keep the shared desk separate.

### CA28S

After **CA27J**, formalise the [extra-answer argument](REVIEW-AGDA-CA27.md#closing-the-counted-probe-gap) with the actual counted caller. Prove realisability on both stores, one affected variant per probe and indistinguishability along an adaptive transcript. Match CA25K's upper bound or isolate the first failed premise. Test n=1, final swap, quota beyond the word and the different promise of an exact answer count.

### CA28T

After **CA27K and L**, deliver equal-worth insertions over a reordering channel. Index a patch by its base and result slice, and track fuel for status. Prove safety for honest replies and state the retry assumption. Test delayed middle insertions, a duplicate endpoint, unchanged count with a status change and a forged row. Do not assume that trimming an append-only reply works here.
