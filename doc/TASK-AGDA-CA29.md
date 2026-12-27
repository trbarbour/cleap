# CA29 and CAF16

[Review](REVIEW-AGDA-CA28.md) · [Handover](HANDOVER-AGDA.md)

## Dispatch

**Seventeen independent starts** on [main at #1143](https://github.com/trbarbour/cleap/tree/b19ded70933e805712f383c5b68402905aaaf960). Read this brief separately. Start A, B, D, H, I, K, M and CAF16 first if capacity is limited. C, E, F, G, J, L, N, O and P are independent too. [Q–T](#after-landing) wait for named landings. No immediate task requires #1144–1146 or a change to CA15B.

Keep **one additional standing thread** on [CAU1](TASK-AGDA-CAU1.md). Read its [latest run](reports/REPORT-CAU1.md). Take Tim's first reported difficulty next, otherwise demonstrate saving and reopening the reader's connector problem in a second process. Test changed input and program, insufficient replay and the suffix against uninterrupted execution. CA29A owns a separate proof experiment and supplies no dependency for the guide.

Claude chooses concurrency. Check worktrees, pending branches and owners including CA23L and #1144–1146. Keep proposed shared changes separate for Tim. No approval of them is assumed here.

- One worktree and build directory per study. For CA29A use only `agda/clients/CA29A/`, `agda/test/refused/CA29A/`, `agda/ca29a/`, `agda/caf3/inventory/CA29A.tsv`, `doc/reports/REPORT-CA29A.md` and `doc/trace/CA29A.md`. Substitute each code throughout. CAF16 owns only `agda/caf16/`, its report and trace. Use disposable copies for mutations.
- No pending study or sibling supplies code, expected answers, performance baselines or proof premises. Leave earlier studies, shared APIs, generator, format, policy, workflows, pin and coordinator files untouched. Use the [single queue](../CLAUDE.md#pull-request-integration) and [integration rules](CHECKS.md). Stagger full checks and reserve exclusive timing slots across streams.

## Acceptance

Connect proofs to the actual landed definitions. State coverage, initial decisions, fuel, order, multiplicity and status where relevant. Include a smallest negative control and a passing neighbour. If a conjecture fails, check the counterexample and prove the useful restriction. Record the base, file roles, commands, results, unresolved assumptions and CI-only checks.

Follow the [two audit classes](ARCHITECTURE.md#agda-audit-classes-and-strictness). Use safe Cubical-compatible checking with fatal warnings. No postulates, holes, unchecked recursion, primitive declarations, builtin bindings or provisional imports in audited code. Keep Strict in approved support. Import required builtins explicitly, including uses in dropped definitions. Inspect inventory proposals and actual import closures. Check refusal discovery and expected diagnostics. Run focused checks, `agda/caf2/run.sh roots` on new core roots relative to agda, the trace check and `CLEAP_AGDA_BASE=b19ded70933e805712f383c5b68402905aaaf960 agda/scripts/check.sh` on clean tracked sources. For later starts substitute the selected landed SHA.

For executable studies compare actual output with an independent model, inspect generated calls and count inner work with matched demand. Measure separately under normal optimisation, interleaving seven rounds after warm-up where practical. Report startup, request counts, median and range, allocation, live-data method, raw samples and timeouts. Distinguish formal bounds from compiled behaviour.

## CA29A

Extract the idea of CA11H.Linked's private three-numeral call rule into one private lemma over the existing translation interface. Use it for change and a separately generated function with different argument use, such as CA19F's bundle. Instantiate a closed client without copying the proof twice. Show which evidence remains specific to each definition. Refuse swapped arguments on an asymmetric case and a wrong supply. Report actual client lines saved, dependencies and a minimal candidate signature. No edits to CAU1 or shared modules.

## CA29B

Adapt CA26P's typed handle to the installed CA19F.Improved. Prove agreement with that client for arbitrary quick and final histories, including a case where the default quick reply would be unknown. Preserve the original quick verdict after settlement. Count report constructions and retained frontiers for final-first, quick-first, repeated reads and discarded handles. Reject cross-policy reuse even when final answers coincide.

## CA29C

Compare CA27D's trie and landed CA19B.Told on complete plans. Derive a bound in inspected name bits including writes and copying. Generate distinct long names sharing most bits, all equal names and a mixture of presets. Find where the simpler reader wins. Check exact observations through a multi-block consumer, including an early cut. Isolate unary position construction from name lookup and state whether any source-only threshold is defensible.

## CA29D

Formalise the [forest inequalities](REVIEW-AGDA-CA28.md#a-cheaper-bound-for-many-projected-blocks) over any finite family of aligned projections with decidable tuple equality. A forest supplied in parent-before-child order suffices. Connect edge weights to CA27F's renamed intersections. Prove the equalities for connected occurrences and multiplicity at most two. Test empty images, identical images, a triangle with no triple, and a cycle showing why all edges cannot be subtracted in the upper bound. No spanning-tree algorithm is required.

## CA29E

Short-circuit CA28P's exact three-block count. Skip pairs touching a known empty image and omit the triple after any empty pair. Prove agreement with in-any. Retain the triple on CA28P's pairwise example unless a separate certificate rules it out. Compare a plan with all intersections empty and one with all equal images. Count actual solves, formula sizes and overhead against the original seven.

## CA29F

Extend CA27E to one explicit nonnegative weight per free Boolean class and bit, with row weight the product. Compute the total weight of the fibre of an attainable tuple by multiplying fixed contributions and sums over hidden choices. Prove it equals summation over extensions. Cover zero factors, complemented occurrences and duplicate selected positions. Give a correlated weight the factorisation cannot represent. Keep random sampling outside the proof.

## CA29G

Recover a route as well as a row and block from CA27P's selected rank without enumerating earlier successes. Replay only the selected assignment against the original plan, respecting earlier decisions and charging the original fuel. Prove agreement with the route of CA25F under coverage. Exhibit the error from treating the assignment as free initial decisions. Include a stopped split and equal answer values with different routes.

## CA29H

Combine CA28H's indexed counting and marks with bounded selection for **one-shot misses**. Stop computing exact counts once rank k is known to fit, using counts capped at k+1 for zero-based ranks. Prove comparisons and residual rank subtraction agree with exact selection, including zero, final rank and past end. Measure bit widths and path visits separately on small and huge ranks. Use a private definition independent of the CA15B proposal.

## CA29I

Give a finite family of active CA28Q sessions a single budget for retained index places. Model an explicit fork, drop, lookup and eviction. First charge shared places conservatively to each live session. Maintain a sum bound and fresh replies under arbitrary histories, declining a fork or clearing cached places when needed. Bound slots separately. Test many cold forks, one shared hot prefix and release before reuse. Report excluded paths, bytes and sharing.

## CA29J

Use CA28F to answer a threshold question. For target k stop when the lower bound reaches k or the upper drops below k. Otherwise return the interval with unused inspection credit and continuation state. Prove soundness, stability of decisive replies and agreement after resumption with one combined allowance under a fixed split order. Include k=0, exact equality at the upper end and a search still cut after a decision.

## CA29K

Combine CA27Q's desk and CA28R's output accounting privately. Reserve enough room for every admitted slot's final frame, including invalid replay and text growth. Prove a global symbol bound, replay and new-work conservation and recovery at the command cap for every admitted search. Keep attempted-page charges on veto. Explicitly handle an opening too small even for refusal. Test two competing slots and a final move. Bound the cap's own work.

## CA29L

Investigate smaller peak residency for CA28R by splitting an internal page into bounded chunks. Preserve the external atomic delivery contract and exact checkpoint on rejection. Identify whether retaining earlier chunks defeats the memory goal. Compare with a two-pass size calculation that charges both passes and requires enough allowance before delivery. Test an oversized last answer, a shorter later checkpoint and exact fit. Report any unavoidable change of service semantics.

## CA29M

Combine CA27M's simultaneous entry bound and CA28M's preparation work bound in one scoped product. Thread the two accounts separately through key collection, nested scopes, early release and failed construction. Prove ordinary traces and conservation. Return places on abandonment while keeping every spent visit charged. Test empty expensive records, a full parent and completion one unit short. Measure first visible output as well as all answers.

## CA29N

Cache the answer to CA28M's membership question on descent for use on return. Prove agreement with fresh lookup under shadowing, repeated keys and nested scopes. Include a key irrelevant to the second tree and a decision that must be restored. Count actual comparisons and retained state in captured and common-last. Compare the cost under zero and abundant work credit. Keep the entry-limit experiment separate.

## CA29O

Extend CA28K's check-reply to a deliberately truncated page at an absolute start and maximum length. Distinguish the next rank, whether more rows exist at the current fuel and ordinary search status. Prove exact agreement with slicing the reference. Require either a full page or absence at the next rank. Test zero length, missing middle, duplicate, overshoot and a cut with no further affordable rows. Compare query labels before accepting.

## CA29P

Investigate the slow natural comparison reported in CA28T for CA27L.recognise. Prove a private replacement with the same Boolean result, then compare the full recogniser on both valid and forged rows, including late failure. Inspect generated calls and distinguish bit size from numeric value. Measure the original with a timeout, a fast comparison and direct recomputation. Leave shared code untouched.

## CAF16

Use landed workflow definitions and available completed run metadata to assess the five-job split end to end. Match like-sized revisions and distinguish gated jobs, queue delay, actual job durations, slowest required path, sum of runner seconds and cancellations. Include setup and state where timestamps or allocation data are missing. Validate analysis on offline fixtures with out-of-order jobs, a retry and an incomplete run. Compare CAF15's predicted gains to observed variation. Keep data collection read-only. No workflow edits, dispatches or reruns.

## After landing

Verify each named implementation, trace, controls and actual batch member on main. Record a single landed SHA and reconcile changes from reviewed heads. Retain the same ownership and tests. No CA29 sibling supplies a premise.

### CA29Q

After **CA28O (#1144)** compare a typed chain client to both installed CA19F.Client and Improved, including nonempty initial decisions where the reference is ordinary search. Separate certified, tried, rejected and ordinary routes. Check order, status, package failure and compiled proof erasure. Measure preset copying under repeated decisions. Propose a minimal named API without installing it.

### CA29R

After **CA28B (#1145)** implement exponential bracketing from budget one capped at the proved limit, followed by halving within the last bracket. Prove the same first loss or absence as linear scan and count distinct probes. Cache endpoints. Compare early, late and absent losses in total visits, allocations and time for each fixed key policy. Cover a zero bound.

### CA29S

After **CA28C and CA28O (#1146 and #1144)** replace a syntactic prohibition on repeated keys by a witness that every remaining evidence key occurs on a consistent path. Target weighed first. Preserve the residual query after earlier decisions. Refuse conflicting repeated choices and a hidden key needed in another draw. Give a counterexample if the intended generalisation fails.

### CA29T

After **CA28C (#1146)** derive the exact residual worst path price for a sequence of fresh disjoint upTo draws forced in full. Prove additivity or identify the missing evaluation premise. Test a selected early value, decided continuation, unreachable suffix and an unused draw. Break the rule by sharing a key or stopping at a guard. Distinguish this exact-price experiment from CA29S's sufficient certificate.
