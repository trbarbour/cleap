# Lean assignments after #867

[Review](REVIEW-LEAN-AFTER-867.md) · [Handover](HANDOVER-LEAN.md) · [Earlier assignments](https://github.com/trbarbour/cleap/pull/867)

## Dispatch

**Fourteen independent starts** on [main at #926](https://github.com/trbarbour/cleap/tree/a5558f9c4fc1f028983c2952829f9404ea8a0f84). Prioritise M95, M96, M98, REP71, REP72 and REP75. M97, M99–101, REP73–74 and REP76–77 can start alongside them. Seven combinations wait for specific previous PRs. None needs a new sibling. Check local owners, especially M82 and ongoing command and CI work. Claude sets concurrency and integrates.

## Delivery

One owner, branch, worktree, writable store, build output and PR per ID S. Use new `Cleap/Bridge/S*.lean`, `Cleap/Tests/S*.lean`, lowercase `scripts/s/`, `doc/reports/REPORT-S.md`, `doc/trace/S.md` and per-module entries and pins. Keep patches as data for disposable copies. Leave common scripts, generators, live CI, public commands, defaults and existing studies untouched. Follow [delivery](STREAMS.md#delivery-for-each-lean-assignment) and [checks](CHECKS.md).

Keep Lean 4.36.0, L13, D29 and the stricter local limits. Check transitive dependencies, with at most propext and Quot.sound for proofs. No choice, proof holes, native proof shortcuts, new axioms or audit exceptions. Supply positive and adverse importing clients, a reproduction command, assumptions, exact observation and first obstruction. A checked counterexample or a precise remaining lemma is useful. Treat this review's examples and [one-extra-tail calculation](NOTE-ONE-EXTRA-TAIL.md) as untrusted input. Copy data privately. Never depend on unmerged code or another new assignment.

Freeze comparisons, budgets, thresholds and held-out cohorts before timing. Book exclusive timing slots. Count preprocessing, failures and replay. Separate kernel and compiled costs, paired gains and losses, tail latency and memory. State whether a result is proved, exhaustively checked for a finite instance, sampled or conjectured.

## Independent arithmetic and command work

### M95

**Bound simplex entries by minors.** On M87 prove a bound on absolute entries after k reachable pivots from a well-shaped initial table with entry bound B. Try a determinant expansion with a factorial factor and an explicit bound for unit columns. Account for revisiting a pivot variable and copied rows. Check k = 0, a nonunit denominator and a sign swap. Isolate the exact representation lemma if the dimension or pivot count conjecture fails. Leave the loop and restart policy alone.

### M96

**Preflight the pivot numerator.** On M57 and M87, derive a cheap bound for the two products and their difference before division, then a separate quotient bound using exactness and denominator length. Prove agreement when the private gate allows a step. Test almost cancelling products, a small quotient with a large numerator, opposite signs, zero and malformed rows. Report whether any genuinely safe step previously refused becomes possible at the same intermediate limit. No assumed result from M95.

### M97

**Restart provenance.** For M30 and M41 reconstruct the first table of a later round from accepted facts. Locate the first operation that can exceed the previous maximum. Prove a bound in terms of supplied row and multiplier sizes or find a checked counterexample to monotone maxima. Exercise a new objective, an exact cut, an unchanged restart and a round with no pivots. Use M76's meter as an observation. Do not assume a whole-finder theorem for M63.

### M98

**A source-level account of negative evidence.** Combine M88 translation and M48 confirmation through a private importing client. Check one translated guard contradiction and one using the requested value's equation. Maintain row provenance back to the actual term and public input. Reject a borrowed row, disabled root, missing totality or value-only proof promoted to all values. Compare translated size and kernel effort with direct discovery, including an original finder stop if available. No new rule.

### M99

**Incremental contradiction reuse.** On M94 and M23 carry an accepted exclusion across a stream of strengthened guards using explicit index maps. Compare the last exclusion with a checked small supporting subset. Test row insertion, reordering, deletion of an unused premise, deletion of a used premise, duplicate rows and a changed public input. Preserve the distinction between contradiction and exhausted orders. Measure lookup and validation against fresh checking. Do not change the cleaner.

### M100

**Cost of equality for a whole displayed reply.** Use M81 and M65 to separate construction, evidence search, equality replay and rendering on the same immutable records. Find cases where evidence discovery costs more than direct equality. Test a hidden answering rule, an alternate true reason and a reply without any omitted rule. Establish an observation-preserving choice between proof paths or report why it fails. No edits to #913 or experiments with worker processes.

### M101

**Compact proof replay.** For M88 measure the gap between the plan of referenced rows and the translated list checked by M23. Prove that removing unreachable lines with a monotone reindexing preserves acceptance and the original end row. Compare sharing before and after pruning. Reject a forward reference, dangling dependency and changed terminal row. Explain how to translate line diagnostics back if pruning changes the first reported error. No change to supplied evidence semantics.

## Independent observer and counting work

### REP71

**Glue the seven surplus projections.** Formalise the first section of the [note](NOTE-ONE-EXTRA-TAIL.md) on injective words. From coverage and 1,958 tails derive exactly one surplus per deletion, two-deletion compatibility and an executable unique reconstruction of w. Work with multiplicities. Include v itself in the |v|+2 count. Test empty and full support, incompatible orderings, repeats and the three-letter cycle which defeats a naive small-alphabet generalisation. No six-table enumeration.

### REP72

**Bijective deletions without the empty tail.** Attack case B directly. Prove equivalence to the empty-surplus case by removing or adjoining the empty word, including membership. Reproduce 3, 42 and 9,348 labeled families for three through five. Seek a seven-letter construction by compatible restrictions or a finite obstruction. Limit the search in advance, for example two CPU hours. Verify any positive result using REP53 and derive the upper bound. Never assume an increasing-pair normalization.

### REP73

**Absent word and cyclic triple.** Assume only the explicit projection equations for a missing w. Prove that omitting each letter of its support gives a tight table. Exclude singleton and pair supports. Prove that the induced tournament is ordered or has just the support triangle as a consecutive cyclic block, and represent each omitted-letter ordering explicitly. Test both orientations and an outside vertex that splits a cycle. Stop before enumerating normalized tables.

### REP74

**Independent search for an absent surplus word.** Reproduce case A with a new checker. Generate the six tables independently from the previous note or check supplied tables as finite data and state the residual completeness premise. Validate all overlap counts, reversed middle omission and 1,308 attempted completions. Seek a compact contradiction trace for each boundary. Check a smaller positive instance, a deliberately omitted branch and a false quota. Keep the empty case separate. Do not use REP62 until landed or rely on REP71–73.

### REP75

**Reduce the tree-oracle gap.** Starting from REP66, seek more than sixteen disjoint blocks with one common left transcript, or an adaptive strategy with worst case below 57. Begin by lifting the last-field obstruction into actual source semantics. Test a field of one value with multiple choice histories and one of two values. Preserve the same environment for each lower-bound family. Distinguish a witness catalogue from all inputs and count complete probes.

### REP76

**Generate the small agreement proof.** On REP67 build a private metaprogram or explicit proof combinators for a fixed fragment with substitution, sharing and final demand. Produce a kernel term for agreement at every fuel and supply on at least two fresh generated examples. Reject an altered sharing point, wrong world and misplaced final match at the layer where each matters. State the residual manual input and cost. No production generator changes.

### REP77

**Certify the counting world.** For a finite fragment of REP69 construct the world and typing evidence from the source before early stopping. Prove that omitted entries cannot be hidden behind zero waiting mass. Compare an empty nested type with an inhabited sibling, a stale name and a cut before a malformed path. Keep the raw cut, exact count and guarantee about the full traversal distinct. Report overhead when all types are inhabited.

## Conditional starts

Confirm the named inputs on main against the [reviewed heads](REVIEW-LEAN-AFTER-867.md#evidence-and-status), including tests, batch membership and final CI. Record a fresh fixed base for each assignment. Reconsider a changed premise. The prior reports describe experiments, not default settings.

### M102

**After M84 and M81A (#897, #913).** Trial refuteOnce and verdict first, then rowsOnce and searchFromOnce, in copies of the actual command. Preserve explanations, rollback and whole-reply confirmation. Compare compiled search, kernel effort and end-to-end timings on the same requests. Include no-certificate paths and success on the first point. Coordinate M82 ownership. Attribute overlapping changes only once.

### M103

**After M91 and M81A (#910, #913).** Trial totality evidence for explicit public numerals through both reply routes. Confirm through settled_eq against the original request. Test all 216 clients, both scopes, hidden and read large inputs, mixed syntax, a partial input and a bad proof. Preserve the old path where numeral evidence is unavailable. No general rewrite of input consumers.

### M104

**After M85 and M92 (#890, #917).** Fit a work prediction by table entries and operand sizes on a training cohort. Compare it with step count and entry count alone on fresh data including long rounds, early refusal and replay. Charge the estimator. Keep a predictor distinct from a guaranteed bound. State what can be known before a step starts.

### M105

**After M89 (#903).** Combine terminal impossible rows with M94 incremental cleaning. Carry the third outcome through one update using actual evidence. Compare detection before cleaning and inspection of the last M53 rows. Test strengthened, reordered and weakened systems, including a dropped premise and an unchanged cleaned set. Keep ordinary stops observable.

### REP78

**After REP62 (#884).** Bridge the word predicate to REP61's normalized list under the explicit empty-tail premise. Derive the seven-field lower bound of 6,397 for arbitrary fixed orders using REP68's tidying and the strict contribution of the empty prefix. Check that discarded repetitions cannot improve the bound. No assumption about an extra tail or REP63.

### REP79

**After REP63 (#905).** Analyse the 2,001-word cover by multiplicity of each deletion and support. Try improving it with a bounded local exact search on a frozen neighbourhood, keeping all exterior coverage obligations. Reject a corrupted boundary and an invalid repeated letter. Verify any improvement with the landed client theorem. Publish negative results as local only. No dependence on the lower-bound assignments.

### REP80

**After REP70 (#898).** Decide whether the proposed nine probes recover y and 2y. Attempt a proof after transporting to one common environment, or construct a pair that agrees on all nine and fails one missing probe. Include the case where the first execution touches both fields. Distinguish nine among 34 probes from ten among fifteen, and sufficiency for every client from agreement on the catalogue.
