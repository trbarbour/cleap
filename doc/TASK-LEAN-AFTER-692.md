# Lean assignments after #692

[Review and recommendations](REVIEW-LEAN-AFTER-692.md) · [Dispatch](STREAMS.md#lean-after-692) · [Handover](HANDOVER-LEAN.md)

## Dispatch

**Twelve independent starts.** Read the briefs, then use [landed #698](https://github.com/trbarbour/cleap/tree/7377f5361e2c0a1999990e0e43848f3728609883) at `7377f5361e2c0a1999990e0e43848f3728609883` for M56–62 and REP39–43. Prioritise M56, M57, M60, REP39, REP41 and REP43. All twelve can run together. Claude chooses concurrency according to memory, build and review capacity. Check ownership before starting. Keep M47, M50, M54, other open studies, CI repairs and Agda with existing owners. Never use a pending result as an import, premise, expected output or benchmark baseline.

**Four conditional starts.** M63–64 and REP44–45 each wait for their own specified inputs only. After the inputs land, verify exact membership including batches, inspect final statements and controls, pin one landed main containing them and record it. If the interface or conclusion changed, re-evaluate the brief before starting. No task depends on another assignment from this page.

## Delivery for every task

- One owner, branch, worktree, writable store and build directory per ID. For S reserve fresh `Cleap/Bridge/S*.lean`, `Cleap/Tests/S*.lean`, optional lower-case `scripts/s/`, `doc/reports/REPORT-S.md` and `doc/trace/S.md`. Keep helpers private. Do not edit earlier experiments, public commands, production defaults, workflows, shared scripts or design documents.
- Follow [Lean delivery](STREAMS.md#delivery-for-each-lean-assignment) and [CHECKS](CHECKS.md). Keep Lean 4.36.0, L13 and D29. Pin headline profiles at most to `propext` and `Quot.sound`, respecting tighter local limits. No proof holes, new axioms, choice dependency, native proof shortcuts or audit exceptions. Include required entries, imports and pins. I43 generates lists during the build. Never commit those outputs.
- Give precise statements, positive examples, broken controls and the first obstruction. Preserve checked counterexamples and useful corrected claims. Distinguish solver stops from exclusions and measurements from proofs. Record trusted inputs, reproduction commands, checks run and those left to CI. For timings reserve a quiet slot across streams, freeze cohorts and limits, alternate order, show coverage, paired differences, tails, failures and raw data. Keep large stress cases away from unbounded finders. No external collection.
- Keep proof work moving locally. Release PRs as capacity allows. Coordinate shared additions and refresh only the selected landing under rule 5. No new live queue experiment.

## Search and certificates available now

### M56 — checked scaling before search

From [M23](reports/REPORT-M23.md) and [M30](reports/REPORT-M30.md), compile each input inequality to a primitive row **with a derivation from original indices**. Divide variable coefficients by their positive gcd and round the signed constant correctly. Preserve zero rows and reconstruct the value equation separately. Map a proof over transformed rows back through the prefix and check against the actual request. This task owns proof references at input, independently of projection cleaners.

Exercise `2c·a = 2c·b + c`, mixed signs, constants just either side of a multiple and an off-by-one reference. Compare bit lengths and estimated candidate counts before and after. Run the original finder only on small bounded controls. Report how many inputs benefit and what happens to derived coefficients.

### M57 — a work bound beyond fact counts

Instrument a private version of one [M30](reports/REPORT-M30.md) simplex step. Derive a conservative bound on intermediate bit lengths from dimensions and current entry sizes, including products before exact division. Give a computable refusal check before an oversized operation. Prove admitted steps agree with the original for valid inputs. Separate a single-step bound from any iterated guarantee.

Use cancellations with large intermediates, a small input whose derived rows grow, zero pivots and both sides of the cutoff. Compare predicted and measured maxima. A cutoff must return unknown. Do not duplicate divisor scheduling.

### M58 — do three-variable objectives earn their cost?

Extend [M41](reports/REPORT-M41.md) privately with a deterministic selection of signed triples on sparse support. Freeze a total objective and pivot budget shared between pairs and triples. Compare pairs alone, all triples on small dimensions and a selected subset. Use the existing active set and archive unchanged. Replay every gain through M23.

Include a constructed three-way bound, a satisfiable neighbour and a case where extra objectives displace a pair. Measure unique gains and losses by ID, proof length and search work. If there is no useful gain, identify the limiting resource. Keep candidates and coefficients small.

### M59 — reuse failed order searches safely

Use landed [M43](reports/REPORT-M43.md) unit chains. Cache only fully exhausted failures with an exact key for residual rows, original variable identities, remaining columns, limits and any other relevant state. Justify each omitted component or keep it. A node-budget stop cannot be cached as exhaustive failure.

Compare with all permutations on small cases and uncached search on sparse systems. Force a key collision in a deliberately weakened version, vary the row limit and test permutations with different reconstruction maps. Report reuse, peak storage and net time. No mixed-column driver here.

### M60 — discharge a redundant remainder condition

Work from [M36](reports/REPORT-M36.md) and [M44](reports/REPORT-M44.md). For a positive modulus prove a sufficient interval-width condition for the existence of an admissible multiple, including the nonnegative witness restriction. Develop a checked way to discharge it from the surviving rows. Keep the full condition on failure.

Handle `a ≤ 2t ≤ 3a` including a = 0, an interval of width d − 1, a shorter singleton missing a multiple and competing lower and upper bounds. Require the recovered witness to satisfy **all** bounds together. Count conditions eliminated on landed M44 examples without changing their order.

### M61 — partial residue coverage

Use [M45](reports/REPORT-M45.md) and M36. Define a small certificate that fixes one coordinate's remainder and leaves other coordinates symbolic. Lift a checked contradiction for a partial class to all completions. Recurse on another coordinate only when needed. Prove exact coverage for exclusion and permit early exit on a point checked against original rows.

Compare with full enumeration for small systems. Delete a child, duplicate a label, vary unused coordinates and interrupt mid-tree. Require every bad negative certificate to fail. Report coverage, certificate size and work limits. Do not assume a common derivation exists.

### M62 — choose between nearby and distant point searches

Use [M40](reports/REPORT-M40.md) boxes and dive as separate landed primitives. Predict which to try first from cheap source features. Compare a fixed order, a maximum-constant threshold and a scale-insensitive feature such as bound-to-coefficient ratios. Freeze the policy on a training set before measuring unseen systems. Hold total work fixed and charge feature extraction.

Include systems multiplied by a common positive factor, identical maximum constants with different nearest solutions, sparse solutions and no solution. Check each returned point, record changed witnesses and tail regressions, and distinguish the any-point contract from an order-sensitive one. No new shared portfolio API.

## Representation studies available now

### REP39 — make a bit result readable

Use [REP31](reports/REPORT-REP31.md) labelled syntax. Construct a final demand that distinguishes true and false while preserving sharing. Prove settledness and preservation of the source multiset, including assignment multiplicity. Identify exactly what changes in the search trace, number of occurrences and required budget. If a final match adds a draw, account for its effect explicitly.

Test a returned free bit, two aliases, a guard fixing the bit, an unused draw and an already settled constant. Give a control that incorrectly classifies an unread value as false. Keep freshness and no-cut premises explicit.

### REP40 — labels at invocation rather than definition

Extend the [REP31](reports/REPORT-REP31.md) model with one closed, nonrecursive, reusable bit-producing definition. Give call sites disjoint name spaces, with a proof for two calls and for a single shared call read twice. Derive a translation to the existing labelled terms and relate outcomes. Keep the grammar small enough that every invocation can be identified.

Contrast independent calls, one shared binding and accidental reuse of a label. Cover a call inside an unchosen branch. Separate fresh names from actual decisions and state why recursion would need more. No production generator edit.

### REP41 — completion counts for nested finite values

Develop a source-level model of finite sums and products of bounded depth from [REP28](reports/REPORT-REP28.md). Count completions of a consistent partial constructor observation by summing alternative counts and multiplying independent active fields. Prove agreement with explicit finite enumeration. State what prevents multiplication for shared fields.

Test a nullary alternative beside a nested optional pair, a partial observation of its inner tag, an inactive child and an alias crossing fields. Require at least one depth-two example. Keep assignment counts separate from unconditional draw histories. No runtime link required in this task.

### REP42 — one environment, two uses of a piece

Using [REP29](reports/REPORT-REP29.md) and [REP32](reports/REPORT-REP32.md), distinguish a shared bit result demanded twice from two evaluations of a piece in the same shared environment. Give a source-level client for each and formalise the strongest safe implication between their agreement tests for a small fragment.

Try a piece with private choice, one reading a shared environment field and one ignoring it. A difference between two ways of running a single piece does not by itself refute equivalence of two pieces. Supply a separating pair if claiming that implication fails. Keep the original procedures intact.

### REP43 — can an adaptive client replace fixed tests?

Use the landed three-field family of [REP32](reports/REPORT-REP32.md). Define a restricted class of clients choosing their next demand from a previously read bit. Fix the observation type and cost before comparing. Determine whether one such client can replace two fixed orders while preserving agreement for all pieces and environments, or prove an obstruction for that class.

Use REP29's separation witnesses and a constant selector that hides an untested branch. Count distinct clients and worst demands separately. Prevent packing an entire test suite into one result by changing the observation. No inference from a finite search to an unrestricted lower bound.

## Conditional starts

### M63 — bounded cuts with dominance

**Wait for M46 and M51.** Compare append-only and replacement policies in a private composition. Charge divisors before term construction, bound active facts and archive separately, and distinguish full, skipped, exhausted and closed. Exhibit a reachable full state where a new proved inequality displaces an old one or prove the invariant ruling it out. Only use an early stop where its hypotheses hold.

Replay the reported lost-point cases and new small controls at equal total work. Compare 100 and 1,000 divisor allowances with and without early stopping. Check old evidence, status and fallback separately. No production cap.

### M64 — order selection for mixed chains

**Wait for M52 and M53.** Compare written order, fewest projected rows and a bit-length-aware score, with and without primitive cleaning. Check exhaustive small orders and replay all 45 difficult cases. Keep original variable identities, lift successful points and retain every residual condition. Compare semantics only on matching eliminated sets.

Report mixed and total completions, peak coefficient size, work and lost orders. Include one cheaper first step with a worse continuation. Use no new memoisation or sibling discharge lemma.

### REP44 — a source-only counting statement

**Wait for REP35 and REP36.** Instantiate the node theorem on the freshly labelled source. Prove the unlabelled count with positive fuel, settledness and an explicit computed budget, without a run-dependent premise. Include a corollary at the computed budget. Check every supply and world conversion.

Test tight, wasteful, cut and unread examples. Show separately that sufficient need not mean least. No dependency on REP39 or general claim about the generator.

### REP45 — lower bounds for five shared fields

**Wait for REP38.** Recompute the five-field upper bound using the actual parity predicate, including zero and one remaining field. Seek necessary orders and alternative groups using the landed model. Begin with one shape and its permutations. Prove that each transported witness corresponds to real source pieces and one common environment.

Recover the four-field criterion as a control, then state proved lower and upper bounds within the precise five-field family. Allow replacement by tests omitted from the upper bound. Failure to find a smaller family proves no minimality.
