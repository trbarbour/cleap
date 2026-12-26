# CA23 and CAF10 — independent work after #753

[Review](REVIEW-AGDA-CA22.md) · [Handover](HANDOVER-AGDA.md)

## Dispatch

**Fifteen independent starts.** CA23A–N and CAF10 start on the same [landed #766 tree](https://github.com/trbarbour/cleap/tree/ebae456899639f7dd39a180768dd92b1036548c9) at `ebae456899639f7dd39a180768dd92b1036548c9`. Read this brief separately. Prioritise A, B, D, E, F, H, J, L and CAF10. Claude chooses concurrency according to capacity. Check local assignments and preserve outstanding work including CA22P. [Five later tasks](#after-landing) require specific landings. No task depends on a sibling in this round.

One owner, worktree and build directory per code. CA23A owns only `agda/clients/CA23A/`, `agda/test/refused/CA23A/`, `agda/ca23a/`, `agda/caf3/inventory/CA23A.tsv`, `doc/reports/REPORT-CA23A.md` and `doc/trace/CA23A.md`. Substitute the assigned code throughout. CAF10 owns only `agda/caf10/`, its report and trace. Generate adverse audit fixtures on disposable copies. Leave shared APIs, old studies, generator, audit policy, workflows, pin and coordination files alone.

No unmerged branch supplies code, expected tables, benchmarks or premises. Stagger full checks, reserve exclusive timing slots and coordinate submissions through the [single queue](../CLAUDE.md#pull-request-integration) under the selected base's [integration rules](CHECKS.md). Let the integrator choose grouping. Keep timing evidence pinned. Recheck affected clients and inventory on selection, including new audit requirements as they land.

## Acceptance

- Connect the claim to the named landed definitions. State the quantified observer and hypotheses. Include a smallest separating case, a faulty variant that the check detects and a passing neighbour. If a conjecture fails, check the counterexample, prove the useful restriction and identify what remains open.
- Follow the [two-class audit](ARCHITECTURE.md#agda-audit-classes-and-strictness). Use safe Cubical-compatible checking with fatal warnings. No holes, postulates, unchecked recursion or provisional imports in audited code. Keep Strict in declared support. Inspect each proposed inventory role from `python3 agda/caf3/gate.py propose`. Run `agda/caf2/run.sh roots` on new core roots relative to agda. Verify discovery and expected diagnostics including `-- expect:` for refusal tests.
- Run focused tests then `CLEAP_AGDA_BASE=ebae456899639f7dd39a180768dd92b1036548c9 agda/scripts/check.sh` on clean tracked sources and check the trace. Report commands, results, trusted inputs and checks left to CI. Distinguish proofs, finite tests, compiler observations and timing.
- For compiled studies demand the actual output, compare to an independent oracle, inspect generated calls and count inner work under matched forcing. Measure separately with normal optimisation, interleaved fresh runs after warm-up, seven rounds where practical. Report setup, allocations, live data method, medians, spread, raw samples, flags and timeouts. Avoid performance gates.

Neither audited class may declare primitives or bind builtins. Give each module its own required imports. Keep a clean baseline control for comparisons. For later studies substitute the recorded integration SHA for the baseline above.

## CA23A

**Choose when to keep a session.** Over CA21A and CA21C, give a private client a sequence of requests with explicit keep or discard decisions between pages. Rebuild a discarded session from its own accumulated count when the next request arrives. Prove equality to uninterrupted observation on both stores. Derive the exact additional work as the sum of the spent prefixes at reconstructions. Exclude replay from the saved count. Exhibit quadratic work for a family of one-step pages and a linear bound when the positive prefixes at successive reconstructions at least double.

Compare keeping, discarding every time and discarding at geometric intervals on equal page schedules. Include repeated zero-work calls, a final discard without a reader and an early answer. Detect saving the quota or including replay in the count. Measure retained space between pages separately from peak during reconstruction. Leave #812 to its owner.

## CA23B

**Validate without keeping the prefix.** Combine CA22A's session-only replay with CA21D's incremental checker on the list reader. Prove equality to the session projection of success, invalidity and pending progress after each allowance. Bound total transitions for a sequence of allowances without restarts. Keep no accumulated answer list between calls.

Test zero, the final transition, one past it and long runs of equal values. Compare peak and retained memory against CA21D and counted requests discarding chunks. Detect an implementation that silently clamps an overrun.

## CA23C

**Explain the next q steps to an answer-aware observer.** For the list session define the finite trace of silent transitions, yielded values and exhaustion, including initial status. Prove or refute that equality of these observations through q exactly characterises equality of page replies under total requested quota at most q. Derive a distinguishing request sequence from a first disagreement when the value type permits it.

Test equal remaining work with different answers, repeated values, zero demand, early satisfaction and a failure after the last yield. Use CA11J and CA20J directly. A result for values alone must state separately what an origin-aware reader would see.

## CA23D

**Limit replay work across repeated moves.** Model store choice and abandonment over CA21A's counted requests and CA21C's replay relation. Keep a cumulative allowance independent of session lifetime. Charge actual transitions, including abandoned work. Prove the global bound for arbitrary histories, refusal only on demonstrated overrun, and progress under an explicit uninterrupted allowance hypothesis. Distinguish suspended, exhausted budget and invalid number.

Use CA21B's nine-step example with T = 10. Alternate eight steps and a move, including a move to the same store. Show the failure of resetting credit. Count all four store pairs. No CA22M import.

## CA23E

**Transport an assignment's position when fuel increases.** Use CA21G and CA21H under coverage. Take the selected row at fuel f and find its position at f + g. Prove both directions and composition across two increases. Show that any changed index stays inside its former halted block when all fates are included. Explain why success-only indices have a different law.

Test the three-bit order change, repeated requested keys, a preset, an unchanged failure and two equal returns. Avoid listing the whole table. Count the old and new route inspections.

## CA23F

**Count assignments once per unpaid block.** On CA20D's actual account compute a cheap interval for eventual wins using one feasibility check per reached unpaid block. Prove soundness under coverage from CA20C and CA19B, without expanding all paid prefixes. Keep a separate status. Establish nesting under more fuel or preserve a counterexample and a revised policy.

Compare always possible, impossible and two-winner blocks. Explain why a feasible parent need not make every prefix feasible. Record number of solver starts, constructed rows and time against fully finishing. No CA22D or I import.

## CA23G

**Produce the first solution inside a block.** Implement a private demand-driven reader for CA19B blocks that avoids constructing all solutions before emitting the first. Prove ordered equivalence to the landed solver with repeated keys, earlier decisions and contradictions. Preserve the full draw price before consulting satisfiability. State the cost of a negative result.

Compare zero, one and all answers on a wide unconstrained block, a late solution and no solution. Count solver nodes and forced rows. Detect reversal and any eager conversion hidden behind a list projection.

## CA23H

**Index a page without repeated descent.** Read a contiguous slice of CA21G's full by-path order by skipping disjoint subtrees and enumerating only the portion requested. Prove equality to taking and dropping from CA20C's actual table, including route and fate agreement with repeated selection. Use coverage explicitly.

Test empty windows, a page crossing a split, an offset past the end, unused keys and a cut. Compare repeated selection, list traversal and slicing with identical numbers of requests and matched output forcing. Include allocation and time spent computing block sizes.

## CA23I

**Count two mixed clauses sharing a private bit.** Extend CA21I privately to a conjunction with one common and one local literal per clause. Partition on the common literals, then count compatible private extensions jointly. Prove equality with explicit tagged enumeration of the noted runtime and specialise to the old one-clause result.

Use (x or y) and (z or not y), with local y. At x = z = false each clause has a private solution separately and none together. Test a fixed y, repeated literal, opposite common literals, two tags and a cut. State the growth in cases.

## CA23J

**Choose a request order or certify an obstruction.** For a fixed covered key set determine whether some permutation gives literal order at all paid splits of CA21F for a fixed fuel. Try constraints requiring the drawn key to precede every other still-open requested key. Prove the equivalence and construct an order or a cycle. Begin with distinct requested keys and explicitly address presets.

Test the opposite y/z priorities of the three-bit tree, zero fuel, unreachable branches and one unused key. Refute treating order on returned values as evidence. State whether an order for higher fuel works at smaller fuel.

## CA23K

**Bound the cost of deciding independence.** Starting from CA20L's tree test, give the inspection its own budget independent of search fuel. A successful verdict supplies separation, running out falls back to ordinary evaluation. Prove ordered outcome and trace equality on both routes. Count every tree inspection and account for comparisons separately. Avoid forcing the uninspected tree in the fallback.

Use deep disjoint trees, a first shared key near the end, a zero budget and a very small requested prefix. Compare source evidence from CA21N where available. This limits the inspection itself even when the reachable tree is very wide.

## CA23L

**Make a productive reference reader.** On Kics.Runtime trees implement a private ordered answer stream preserving the whole outcome at every fuel. Prove prefix equality for arbitrary demand, plus the full status law when it is requested. Keep the statement about producing a prefix separate from the cost of finding status.

Measure zero, one, a middle prefix and all on generated CA11H and CA10F queries. Count forced nodes, sibling subtrees and retained closures. Include a long failing left branch and an early answer before a cut. Keep the generic join unchanged.

## CA23M

**Certify an order-sensitive alternative for the fee query.** Use CA21O's source and arithmetic results and CA20M's generated search. Derive a direct arithmetic enumerator in the generated order for complete fuel and prove list equality, multiplicity and correct status. Below the price use the existing generated query as fallback unless a separate partial theorem is proved.

Compare the direct and pruned clients on empty, one-payment and many-payment cases, including first demand. Test the incorrect ones-first order and the fee-free equation. Preserve the distinction between a proof of arithmetic membership and search order. This is a new enumerator, separate from CA22P's certificate composition.

## CA23N

**Test symmetry of the answer relation.** Give an explicit involution on a symmetric two-draw example using the landed source and search vocabulary. Prove equivariance for the complete ordered list with the correct action on positions, or a permutation and the failure of literal order. Use an instance with two exchanged solutions and no fixed solution. Prove why an invariant choice of one witness is impossible there.

Check finite fuel separately. Identify which of supply, order, query and returned tuple must transform. Include an asymmetric input and a symmetric instance with a fixed solution. Give a concrete consequence for a first-answer API. No dependency on an architecture PR.

## CAF10

**Measure order sensitivity from a clean checkout.** Use the landed single audit and the pin. Compare fresh individual imports, a combined import and several permutations of small root sets. Include a literal supplied by an unrelated earlier import, a retained definition, an unused private declaration, a module with an explicit import and a passing no-literal twin. Inspect the actual retained interfaces and record whether the discrepancy is in elaboration or in the collector's evidence.

Check a representative sample of current roots in isolation against the combined run, recording time and duplicated checks. Propose a cheap independent regression test and state its coverage. Do not reproduce the pending verdict implementation or change CI.

## After landing

Release independently when each named change is verified on main, including the exact members of any batch. Review differences from the provisional report. Pin one resulting commit per task and run the original controls. Do not stack on an open branch.

### CA23O

After **CA22B and M**, join the canonical text reader with both stores. Require an explicit choice between adopting the stored first limit and matching a caller-provided limit. Prove text rejection precedes any search, and page correctness after successful validation. Cover malformed, mismatched, in-range but different, overrun and repeated-move cases. Measure the cost of parsing separately.

### CA23P

After **CA22G and H**, replace repeated open-key recounting in successful selection with the index. Prove equivalence including refusals, first rank of an uncovered duplicate and inverses under coverage. Preserve the order of the word independently. Compare early and late results with identical request counts and no hidden table.

### CA23Q

After **CA22L and O**, compute a single price test in the indexed client. Prove equality of the quick verdict including the unknown reason and of the settled outcome. Distinguish joint demand from status alone. Measure all four combinations of one test and indexing on the same build. Include no skips, low fuel, carried and unused draws. Recheck the estimate of 9 ms.

### CA23R

After **CA22J, K and N**, compose source separation, optional dynamic checks and an actual dependent continuation. Establish the trace theorem at the true remaining budgets. Verify stable decisions and spare fuel on both fallback paths. Measure first and full demand with both cheap and expensive continuations. Keep the environment premises explicit.

### CA23S

After **CA21J**, prove the missing length and saturation results for distinct projections. Derive the attainable universe from repeated coordinates and presets and prove completeness at its size even at a cut. Show when counting all bit strings is a loose upper bound. Test earlier insertions on refinement and preserve a witness for each tuple.
