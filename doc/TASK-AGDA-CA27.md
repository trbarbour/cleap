# CA27 and CAF14

[Review](REVIEW-AGDA-CA26.md) · [Handover](HANDOVER-AGDA.md)

## Dispatch

**CA27A–N and CAF14 can start independently** from [main at #1005](https://github.com/trbarbour/cleap/tree/d4b040b4e08da41f331411834f5893cb8300a5ec). Read the brief separately. With limited capacity prioritise A, D, E, G, I, M and CAF14. Claude chooses concurrency after checking active worktrees, branches and PRs. Preserve existing owners including CA23L, CA26P/R/T, #979 and #1006. No start requires a CA26 or CAF13 result. [O–T](#after-landing) have separate gates.

- One worktree and build directory per study. For CA27A use only `agda/clients/CA27A/`, `agda/test/refused/CA27A/`, `agda/ca27a/`, `agda/caf3/inventory/CA27A.tsv`, `doc/reports/REPORT-CA27A.md` and `doc/trace/CA27A.md`. Substitute each code throughout. CAF14 owns only `agda/caf14/`, its report and trace. Use disposable copies for mutations.
- No pending study or sibling supplies code, expected answers, performance baselines or proof premises. Leave earlier studies, shared APIs, generator, format, policy, workflows, pin and coordinator files untouched. Use the [single queue](../CLAUDE.md#pull-request-integration) and [integration rules](CHECKS.md). Stagger full checks and reserve exclusive timing slots across streams.

## Acceptance

Connect proofs to the actual landed definitions. State coverage, initial decisions, fuel, order, multiplicity and status where relevant. Include a smallest negative control and a passing neighbour. If a conjecture fails, check the counterexample and prove the useful restriction. Record the base, file roles, commands, results, unresolved assumptions and CI-only checks.

Follow the [two audit classes](ARCHITECTURE.md#agda-audit-classes-and-strictness). Use safe Cubical-compatible checking with fatal warnings. No postulates, holes, unchecked recursion, primitive declarations, builtin bindings or provisional imports in audited code. Keep Strict in approved support. Import required builtins explicitly, including uses in dropped definitions. Inspect inventory proposals and actual import closures. Check refusal discovery and expected diagnostics. Run focused checks, `agda/caf2/run.sh roots` on new core roots relative to agda, the trace check and `CLEAP_AGDA_BASE=d4b040b4e08da41f331411834f5893cb8300a5ec agda/scripts/check.sh` on clean tracked sources. For later starts substitute the selected landed SHA.

For executable studies compare actual output with an independent model, inspect generated calls and count inner work with matched demand. Measure separately under normal optimisation, interleaving seven rounds after warm-up where practical. Report startup, request counts, median and range, allocation, live-data method, raw samples and timeouts. Distinguish formal bounds from compiled behaviour.

## CA27A

Prove or delimit CA25A's family `late 1 (2k − 2) 2` at solver budget k ≥ 2 and fuel one. Derive the residual constraint order and inspections at the first differing prune, then the two quick verdicts and common settled outcome. Test k=2 and its neighbours in length and budget. Explain why k=1 needs separate treatment. Finite examples alone leave the induction open.

## CA27B

For generated chains of independent upTo draws followed by one terminal test, derive when one path encounters every open draw key. Start with fresh disjoint names, take the longest draw routes and account for preset decisions. Connect the resulting lower bound on exhaustion fuel to the evidence price in CA19F and CA20F. Break the argument with a branch-specific draw or an early guard. State exactly where translation or pruning restricts the theorem.

## CA27C

Build a private combiner for CA19F.Client quick replies on **one query and fuel** at two solver budgets. Use soundness against the common reference to rule out conflicting known statuses and retain any known status. Preserve answer order without appending duplicate lists. Compare early exit, always paying both and a single combined budget. Give a witness or proof for each claimed dominance. Reject mixing fuels.

## CA27D

Index CA19B's positions by key in one pass. Use the index to answer first-position and preset queries and generate a private constraint list. Prove the lookup invariant on every prefix and acceptance equivalence with Told, including repeated decided keys. Count key comparisons, writes and storage as a function of positions and distinct names. Test all distinct, all identical and widely spaced numeric names. Avoid allocation proportional to the largest name.

## CA27E

Construct the fibres of CA24K's projection. Given one attainable tuple, extend it using one Boolean per hidden free class and prove both inverse laws against full satisfying rows. Cover negative signs, a repeated selection, empty selection and conflicting literals. Count extensions separately from distinct visible tuples. Show where a non-uniform external weight breaks uniform sampling over witnesses.

## CA27F

Count the union of projections of **two** CA24K blocks on a common ordered Boolean interface. Rename hidden positions apart and equate corresponding selected bits in a joint store. Prove that projecting the joint solutions gives the intersection, then establish union + intersection = left + right for distinct tuples. Test a hidden conflict that disappears under renaming, disjoint visible sets and equal images with different numbers of completions. Compare to small exhaustive tables.

## CA27G

Give CA25F a reusable index for many request-order selections. Use CA23P as a guide to counting open names. Cache prefix counts or residual path sets only when requested. Prove that each lookup agrees with fresh selection for arbitrary request histories. Include repeated names, preset bits, crossed tree order and out-of-range indices. Count retained entries and path scans for neighbouring, repeated and widely separated ranks.

## CA27H

Extend CA25G's pricing analysis to a finite tree of sessions forked from immutable snapshots. Bound total repeated pricing by the branches that first demand each still-unpriced block. Prove the bound collapses on a line. Exhibit arbitrarily many charges after a cold fork and compare a fork after warming. Charge preparation too. State what physical sharing would additionally require of compiled code.

## CA27I

Bound output from CA25T openings. Count actual encoded checkpoint symbols and page payload under an explicit size function. Reserve room for the final text before accepting a command or supply a checked rollback. Prove that a refused reply cannot advance the externally resumable position past an undelivered answer. Test exact fit, one symbol short, a position gaining a digit and an empty page. Keep replay credit separate.

## CA27J

For CA25K's two-snapshot comparison, restrict probes to **fresh** CA11J starts and ask how soon an isolated difference can occur. Construct an indexed family in the actual tree syntax, compute its initial silent cost and prove which answer limits and quotas expose the difference. Include a terminal versus nonterminal control and compare replies with and without costs. Derive a lower bound in the original horizon, charging any setup transitions.

## CA27K

Make CA25M absolute-limit updates safe under lost, duplicate and reordered replies. Label each range with the fixed query and starting count. Prove an acceptance rule maintains an exact prefix and retries can fill a gap under explicit delivery assumptions. Separate status freshness from count, testing two limits giving the same count. Refuse stale overlapping appends and a different query. Measure retained metadata against replaying all old answers.

## CA27L

For CA24H's equal coefficients derive a minimal state for repeated absolute-limit updates returning **insertions in order**. Classify reachable old slices, including t=0, one endpoint, two endpoints and no interior. Prove sufficiency and separate any states claimed necessary by a future request. Give an append-only failure and a checked insertion between old endpoints. Distinguish maintaining a valid slice from validating supplied data.

## CA27M

Bound simultaneously live entries across nested CA24N records. Thread one allowance through construction, suspended parents, consumption and release. Prove conservation and exact ordinary ordered observations on fallback, including zero allowance and failure after a parent has emitted. Exhibit two individually fitting records that exceed the joint limit. Charge failed construction and compare live entries with measured residency. Keep continuations and bytes explicit exclusions where unbounded.

## CA27N

Test whether CA24N can reuse a second-tree record across different decision histories with identical restrictions to the names it reads. Derive a sufficient key including fuel, reattach unrelated decisions to results and preserve order, multiplicity and status. Use permuted histories as a positive test. Omit one read bit or fuel in negative tests. Compare key construction and saved work on both useful and single-use records. Stay within a single invocation.

## CAF14

On #1005 reproduce the landed study assignment from the checked-in routing logic. In a private offline script compare three and five groups under directory additions, removals and a single heavy outlier. Verify every eligible file exactly once and reject duplicates and omissions. Separate per-job sequential peaks from simultaneous processes. Use identified historical measurements where available and labelled synthetic stress cases otherwise. Treat missing and cancelled samples as unknown. Report slowest job, aggregate work, reassigned files and sensitivity to memory variation. Supply deterministic fixtures. No CI dispatch, retry or workflow edit.

## After landing

For each start confirm every named prerequisite on main by files, exact batch members, report and controls. Record one landed SHA and reconcile changes since review. Keep the same private ownership and acceptance rules. No CA27 sibling is a premise.

### CA27O

After **CA26O** and rechecking #958, compare both repaired modes directly with CA19F.Client and ClientRight. Prove exact agreement after erasing reasons in one mode and information refinement in the other. Exercise x,y,x, an empty sum and disjoint branches. Compare both indexes, first-key recovery, retained space and repeated requests. Leave CA26P's handle separate.

### CA27P

After **CA26D, E and F**, rank and select across several disjoint successful blocks in request order by summing counts conditional on each prefix. Prove disjointness at the observation used or reject the input. Fix fuel before conditioning. Check interleaving blocks, a projected collision and a prefix that would save fuel if decided early. Compare to CA25F.

### CA27Q

After **CA26H and Q**, combine reserved replay with a shared ordinary-work allowance. Prove both balances and provide a way to recover the final checkpoint at the command cap. Test competing slots, invalid overrun, exhausted allowance at exact quota, a declined move and a last-command replay. State exactly when progress is promised.

### CA27R

After **CA26M and N**, choose between ordinary and limited product before constructing a record from source evidence. Prove semantics for every forecast and allowance. Measure preparation before first output, overflow and reuse on shared-first and shared-last terms. Include a correct forecast with zero reuse. Keep CA26R's continuation policy out of scope.

### CA27S

After **CA26L and S**, connect generated 2x+3y payment to a prepared line across many fuel increases. Prove a closed state transition preserving the split needed for the next update and the generated order. Test reversed draws, tied prices, empty and singleton lines and three consecutive extensions. Count compiled step searches and ensure preparation is shared.

### CA27T

After **CA26I and J**, formalise the [count-only bound](REVIEW-AGDA-CA26.md#an-optimal-count-only-probe-bound). Prove the adaptive lower bound with reachable snapshots on both stores and implement balanced search including absence. Separate the one-probe absence contract at L=7, k=1. Give controls for k=0, k>L, a counted reply and status leakage. Count total replay work separately from probes.
