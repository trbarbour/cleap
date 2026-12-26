# Lean assignments after #654

[Review](REVIEW-LEAN-AFTER-654.md) · [Dispatch](STREAMS.md#lean-after-654) · [Fixed source tree at #675](https://github.com/trbarbour/cleap/tree/790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54)

## Dispatch and delivery

Read these briefs first, then use **`790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54`** for every investigation. Start unclaimed M46, M47, M48, M53, REP35 and REP38 first. All fourteen can start immediately. Claude chooses concurrency according to available memory, CPU, review capacity and current work. Reserve exclusive slots for comparative timings only. Preserve existing owners, including M39, M43, CI and Agda. Close out REP33 as described in the review.

* Use separate branches, worktrees, writable stores and build outputs. Never import a sibling or pending head. The fixed tree has all prerequisites. For ID S own new `Cleap/Bridge/S*.lean`, `Cleap/Tests/S*.lean`, lower-case `scripts/s/`, `doc/reports/REPORT-S.md` and `doc/trace/S.md`. Put any proposed patches under that private scripts directory and test them on disposable copies. No edits to earlier studies, live commands, solver defaults, workflows, shared scripts, design documents or policy.
* Follow [Lean delivery checks](STREAMS.md#delivery-for-each-lean-assignment). Keep Lean 4.36.0, L13 and D29. Pin headline theorems with at most `propext` and `Quot.sound`, keeping stricter limits. No holes, choice dependency, native proof shortcuts, new axioms or audit exceptions. Include all required registration, imports, pins and generated records in the study. Keep shared changes mechanical. Run the applicable checks and report what was left to CI. The integrator handles overlaps on the selected landing under current [rule 5](CHECKS.md).
* Give a precise claim, positive case, negative control, first failure boundary and recommendation. A checked counterexample or isolated obstruction is valuable. Keep refusal, exhaustion and impossibility distinct. For experiments freeze cohorts, work caps and measures before comparison. Preserve raw data, commits, commands, project settings and hardware. Show medians, tails, failures and coverage under equal budgets. Label simulations. Use process time and memory limits for stress tests. Do not rerun known unbounded giant examples in the original finder.
* Work locally as the queue drains. Release ready PRs according to capacity without waiting for company. Only the integrator refreshes a selected landing. Keep any required single landing intact even when it costs a batch opportunity.

## Search and checked replies

### M46 — bound divisor exploration before allocation

Start at [M30Bound.cuts](../Cleap/Bridge/M30Bound.lean) and [M45](reports/REPORT-M45.md). Privately replace eager enumeration with a budgeted iterator across rows and rounds. Charge each attempted divisor before constructing its terms. Prove a generated-candidate bound and agreement with the old sequence when the allowance suffices. Distinguish exhausting the allowance from exhausting possible cuts. Preserve normal replay.

Test empty rows, maxima 0, 1 and 2, exact cutoff, a large **derived** coefficient from smaller rows and `2c·a = 2c·b + c` up to c = 10⁶. Include a 10⁹ row only on the bounded route. Measure peak memory, maximum integer size, lost answers and stop reasons against small M33 and M45 controls. Explain what remains unbounded.

### M47 — read replies by execution with kernel confirmation

Use the existing command reader and [M33](reports/REPORT-M33.md), with no M30 extension. In a private harness run ordinary executable search and reify its proposed reply. Demonstrate precisely which theorem justifies each displayed field, including a miss, cuts and reason. Preserve exact witnesses where promised. If a field still requires full reduction, identify it and time it separately.

Compare with Meta reduction on real checked-in queries and wider generated controls. Corrupt the value, source, status and a cut independently. Require refusal or verified fallback, with clean retry. Separate execution, conversion, kernel and whole-command costs. No executable result may be used as a proof.

### M48 — compatibility of supplied derivations

Use [M38 option A](reports/REPORT-M38.md) only. Reproduce the small patch in a scratch copy, enumerate downstream matches including M33, and test existing table roots, inventories and prior replies before and after. Check both scopes, a partial value, a changed request and a valid derivation borrowed for the wrong goal. Give the first invalid line and reason without trusting the diagnostic.

Compare extending the evidence datatype with a separate confirmation entry point in terms of affected dependencies and client changes. Include rollback, registration and retry if declarations are produced. Return a minimal adoption patch as data and identify any remaining policy decision. No automatic finder or option B.

### M49 — time the proposed point portfolio

Run [M40](reports/REPORT-M40.md) boxes then dive as one program at prefix sizes 0, 20, 200 and 2,000. Compare boxes alone, dive alone and the full split baseline on the 3,106 old stops and 800 distant cases. Share one total budget including failed prefixes. Record overlap by request ID, time to first checked point, fallback frequency and changed witnesses.

Check points on original terms. Include an inconsistent case and an exhaustion. Keep externally supplied points separate. Explain whether a short prefix is worth keeping for each cohort without inferring user frequencies.

### M50 — replay large numeral witnesses

Isolate [M40](reports/REPORT-M40.md) point verification from finding. Hold the term shape fixed and vary magnitude, including both sides of 30,000 and powers of two. Attribute cost to reification, numeral reduction and checking. Compare the current route with a private constructive arithmetic lemma or compact equality certificate that proves the same claim about the original term.

Test zero, off-by-one, wrong variable order and a guard false only at the largest value. Record kernel time, expression size and proof profile. If the term representation forces linear reduction, identify the earliest forced expansion and a minimal interface proposal.

### M51 — retire search facts without breaking proofs

Using [M41](reports/REPORT-M41.md), separate active facts from the proof archive. Try dominance and one deterministic eviction policy before any three-variable sums. Prove retained lines still refer to valid earlier evidence and replay every claimed exclusion through M23. Do not assume eviction preserves search coverage.

Use the 60- and 100-fact arms, including the ten additional split wins at 60 and satisfiable neighbours. Compare peak live facts, retained lines, proof size, lost answers and time. Force an evicted ancestor to be used transitively and a deleted reference to be refused. Bound archive growth separately.

## Projection and reuse

### M52 — exact primitive rows

Combine [M42](reports/REPORT-M42.md) pointwise thinning with division by the gcd of the variable coefficients. Prove equivalence on natural assignments with the correctly rounded signed constant, preservation of lifting and idempotence of the normalisation. Treat all-zero left sides explicitly. Never flip an inequality by changing sign.

Test negative constants, incompatible bounds, duplicate normals and the 45 hard systems in matched orders. Compare simple, pointwise and normalised pointwise with row peaks, coefficient bits, refusals and cost. Distinguish a normal form for a row from a canonical description of a model set.

### M53 — chain mixed columns while rows suffice

Construct a driver from landed M35 and [M44](reports/REPORT-M44.md) only. Accept an explicit order of original indices. Continue exactly when the new obligations have a proved row representation. Return the residual condition and reconstruction information on a stop. Prove both directions of visible satisfaction and lift a witness through multiple links.

Measure completed chains separately from available first steps on the 33 mixed cases. Test absent columns, an invalid index, two locally least choices under different orders and the first genuine congruence. Dropping a parity condition must fail a control. No backtracking or new normaliser required.

### M54 — certify a redundant inequality

Address the rational-combination experiment in [M42 §5](reports/REPORT-M42.md). Check a positive multiple of the removed row against a nonnegative integral combination of retained rows and natural lower bounds. Clear denominators explicitly. Prove deletion preserves all models and witness lifting. Prevent mutually circular deletions by a checked sequence or retained support.

Include transitivity, zero multiplier on the target, reversed sign and two rows each citing the other. Replay on the 45 cases and compare pointwise alone with certified combinations. Separate the gain requiring rounding. A heuristic may propose multipliers but only a checked implication authorises deletion.

### M55 — one exclusion covering many residues

From [M45](reports/REPORT-M45.md) start with a fixed nonnegative combination and affine dependence on remainders. Derive a conservative lower bound for the combined constant over the entire residue box. Check the variable coefficients too. Prove uniform contradiction when the bound suffices. Identify exactly where intermediate divisions prevent reuse.

Compare with ordered exhaustive evidence on small systems and the reported shared-multiplier subset. Include a zero minimum, one satisfiable corner, correlated residues and a duplicated case. Fall back to explicit coverage or unknown. Report the fraction actually covered, replay size and time, including time to find the common certificate.

## Representation and observation

### REP35 — generate fresh labels constructively

Build an unlabelled version of [REP31](reports/REPORT-REP31.md)'s grammar with binding and sharing. Thread a supply through translation, prove disjoint allocation and `Fresh`, and show preservation of source outcomes with multiplicity. Instantiate the landed counting theorem with settledness and budget still explicit.

Contrast one shared draw with two independent draws, nested binders, unequal branches and an intentionally reused label. Check correspondence on existing examples without inferring a theorem about the production generator.

### REP36 — a sufficient node budget

For landed REP31 labelled terms derive a computable upper bound for one positive-fuel round and prove that it rules out a budget cut under stated premises. Begin with literals, alternatives and sharing, then include posted tests or isolate the first obstacle. Count failed work as well as successful leaves.

Test a refused guard, many paths with the same result, a shared choice, unused branch and a tight example one node short. Compare bound and observed work. Keep freshness and settledness as inputs. Do not infer that a small answer count implies a small budget.

### REP37 — conditional worlds for finite constructors

Study the first obstruction in [REP31 §5](reports/REPORT-REP31.md) with a finite sum having one nullary constructor and one carrying two bits. Define source assignments and their restriction to active fields. Give a constructive decomposition and a path-count theorem for a small explicit translation, or identify exactly why the existing link cannot express it.

The unrestricted type has five inhabitants. A guard selecting the nullary branch leaves one, and inactive bits must contribute no multiplicity. Include aliasing of the two bits and a partially demanded constructor. Distinguish value counts from draw histories and search occurrences. No recursion or runtime change.

### REP38 — which four-field tests are necessary?

Instantiate [REP32](reports/REPORT-REP32.md) for four shared bits and a shared bit result. Reproduce the 108 to 92 reduction. Partition remaining orders by symmetry only with a justified relabelling map, checking the effect of nesting. Use REP29 witness techniques to separate representative orders or prove another redundancy.

First recover one known three-field necessity witness and a dropped order implied by the others. For each new necessity claim supply actual source pieces and one common environment agreeing on all other retained tests. Verify them in Lean. Report proved lower and upper bounds within this family. Search exhaustion alone settles nothing. Keep the three-field executable procedure unchanged.
