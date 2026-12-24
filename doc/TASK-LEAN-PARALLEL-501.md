# Independent Lean work while #501 is in review

24 December 2026 · [Review and numerical experiment](REVIEW-LEAN-DURING-501.md) · [Dispatch](STREAMS.md#lean-work-alongside-501) · [Fixed main](https://github.com/trbarbour/cleap/tree/fc3044219e04c35b14e88c5f5226a5a1c39301d9)

## Common brief

Start any of the ten rows independently. When slots are scarce start M23, M24, REP17 and I30 first. Match owners and paths before dispatch. Leave earlier branches and their reviews, CI fixes and production changes with their existing owners. Reserve heavy measurement slots across Lean and Agda. Nobody waits for a sibling report to begin.

1. Read this merged plan, then use `fc3044219e04c35b14e88c5f5226a5a1c39301d9` for the first experiment. Record that revision, actual worktree base and toolchain. Work in a separate branch, worktree, build and output directory per assignment. No shared writable cache, sibling imports, pending fixtures, copied PR implementations or premises established only on open heads. The review's observations are hypotheses to check. Use only the fixed tree for executable inputs.
2. For S own new `Cleap/Bridge/S*.lean`, `Cleap/Tests/S*.lean`, optional `scripts/s/` with the lower-case code, `doc/reports/REPORT-S.md` and `doc/trace/S.md`. I30 owns scripts and documents only. Use unique names. No new public command, production patch, policy edit, CI change or live queue operation. Run invasive comparisons only on disposable copies with reproducible drivers. Keep the validator, reader, solver, generator, CI and Agda work separate.
3. Follow [delivery rules](STREAMS.md#delivery-for-each-lean-assignment) and [CHECKS](CHECKS.md). Preserve Lean 4.36.0, L13, D29 and stricter local limits. No new axiom, hole, native proof shortcut or audit exception. For Lean work run the tracked Lake build, tests, coverage, inventory and applicable script checks. Tie each headline proof to its axiom profile. Isolate mandatory additive import, inventory, pin and registration changes in the owner's tree. For generated declarations exercise failure, rollback and retry. Test tools against the baseline's real files.
4. Return one PR per task, with reproducible commands, precise premises, failures and remaining trust. Distinguish theorems from finite trials and externally proposed data. Where a target fails supply a minimal counterexample and prove a restricted result. Record the exact head at readiness. Coordinate submissions with the integrator rather than repeatedly pushing a waiting branch. The single integrator refreshes only the selected PR, reconciles mandatory lists, regenerates after local merges and verifies the combined tree. If main has advanced, rerun the relevant controls and report discrepancies. Existing authorisation and green gates stay in force.

## M23

**Can integer rounding explain the remaining requests using short checked derivations?** Use [M13Sum](../Cleap/Bridge/M13Sum.lean), [M15Sum](../Cleap/Bridge/M15Sum.lean) and [M17 inputs](../scripts/m17/outcomes.tsv). Own a new experimental proof format. Work from integer arithmetic, independently of the pending solvers.

1. For rows `a·x + k ≤ 0` prove exact division of the variable part by a positive common divisor with upward rounding of the constant. Test a negative constant with a remainder, positive constant, divisor one, zero coefficients and a non-divisor. Refuse zero divisors. Treat a constant contradiction separately.
2. Build an executable checker for a finite sequence of references to original rows, nonnegative combinations and division steps. Reconstruct the rows from the request. Enforce dimensions, parent order, nonnegative factors and divisibility. Account for nonnegativity of unknowns. If substituting a requested variable, prove why both directions of its equation justify the substitution. Check the final contradiction. Derive exclusion for that total requested value, or whole-system absence only when no requested equation was used.
3. Replay A:10830 at 0 first. Then try A:645 and A:1895 at 3, A:8533, A:9648, A:13958, A:17996 and A:18624 at 0, and A:15036 and C:4679 at 3. Compare no rounding, input only and every combination. Reproduce or explain the 842/849/852 prediction over the original 900. Freeze each proof the checker accepts. Include a satisfiable row set and certificates with a forward parent, bad sign, wrong constant and wrong request.
4. Report replay time, proof depth, shared steps, coefficient sizes and failures. Treat the 562 E systems as a secondary sample if affordable. Do not import M24, M25 or assume any M21 classification. No general completeness claim.

## M24

**Can a valid ordinary multiplier be returned before the next pivot exceeds a limit?** Work only with the [existing finder](../Cleap/Bridge/M14Find.lean), its original order and original certificate language. No integer rounding. No requirement to implement a pending pivot policy.

1. Add a local candidate scan at the initial rows and after each completed step. Start with a positive constant and zero coefficients. Then test the more general nonnegative-coefficient criterion. Recheck every candidate against the original rows with `refutesN`. Explain the effect of implicit nonnegativity rows and signed equality multipliers.
2. Preserve the complete pair pass, its first certificate and support-two guarantee. Prove soundness irrespective of the pivot order. Compare immediate return with remembering a valid candidate and using it only if a later step would stop. Identify which mode preserves old successes and whether their costs differ.
3. Reconstruct E:690 and E:3288 from the original recipe. Check the two vectors in the review directly, then measure when the old order first finds them. The review used another ordering for discovery. To isolate the scan, also replay fixed pivot permutations or enumerate the 120 permutations on just those two examples, with limits for each. Include a positive constant with a negative coefficient, a malformed multiplier and a valid vector found exactly at the limit.
4. On E, record saved work, overhead on misses and altered certificates by ID at 200 and 500. Keep stops separate from completed misses and successes. Never raise the resource limits or change the table.

## M25

**When does a finite box give a genuine exclusion?** Use landed [M15](reports/REPORT-M15.md) and [M16](reports/REPORT-M16.md) only. No dependency on a pending witness search. Own a small independently checked bounded-enumeration model.

1. For each variable require a checked upper bound deduced from the original rows by supplied nonnegative combinations. Prove the inferred bound over natural solutions. Check signs of all remaining coefficients. Include explicit handling of dimension zero, negative bounds and an unbounded coordinate.
2. Prove coverage of a finite box by a simple enumeration or a splitting tree. Separate found, fully exhausted and work exhausted. Derive an exclusion only from complete coverage and valid bounds. Combine with a total requested value on one real M15-style example.
3. Try the ten requests named in M23 independently using the baseline generator. Give one certified bounded example and one where an unbounded coordinate blocks this method. Include a solution just outside a claimed box, a point on the last face, a fractional feasible region with no integral point and an interrupted last branch.
4. Distinguish a bound on integer candidates from a count of rational solutions. Report box volumes, proof size and when an explicit upper-bound proof costs more than the enumeration. No general-purpose solver or dependency on M23.

## REP16

**How small can the constructor-demand basis be for a nested product?** Use [landed REP9](reports/REPORT-REP9.md) and [REP9Basis](../Cleap/Bridge/REP9Basis.lean). Start with one bit beside a pair of bits.

1. Reproduce the reduction from 325 sequences to 65. Define a candidate deletion rule for an inner constructor when a descendant is demanded later, and another for when it was already demanded. Specify which prefix observation is needed to reconstruct a wait or an event between the two demands.
2. Test independent sibling choices, a shared coin, distinct coins at the same place, an unused subtree and a client making its own choice between demands. Compare full outcomes including remaining alternatives and the place where a run waits.
3. Prove reconstruction for safe deletions and both directions for the reduced test family on that type. If a proposed deletion fails, keep the smallest separating terms and the corresponding test. Give separate evidence for sufficiency and for each necessity claim. No assertion of minimality from sampling.
4. Return an executable enumerator, test counts and a conjecture for the next depth. Stay in source semantics. Leave generated matches to REP17.

## REP17

**Can a generated match inspect the constructor without demanding either field?** Start from [REP3Demand](../Cleap/Bridge/REP3Demand.lean), [REP6](reports/REPORT-REP6.md), REP8 and REP9. Use local hand proofs. No extension of the written command or reliance on REP11.

1. Write one real closed Boolean-pair query whose actual matcher returns a constant. Compare its emitted function with a constant that ignores the entire scrutinee. Determine whether the compiler preserved constructor demand. A simplified-away match is a finding to record.
2. Establish the known-pair equations at zero and successor for the real matcher, including failure, cut, guard and choice. Derive the one-map observation using exposure. State a precise bridge to REP9's constructor consumer, supplying an independent origin table. Do not force this observer into C6's older term grammar.
3. Use the diagonal pair, a choice inside an ignored field, a choice between pairs and an unknown at zero. Compare decisions, waiting place, unused input and the effect of a tight budget. Include a wrong matcher with the same extensional result.
4. Return a theorem for one observer with explicit premises. List what would still be needed to lift the five-test equivalence to generated programs. No assumption of proof coverage for the other four.

## REP18

**What extra observation is needed for an open piece with one shared bit?** Use only [REP5](reports/REPORT-REP5.md) and its C6 source dependencies. Keep the hole at a fixed outer binding. Leave arbitrary-depth substitution to its current owner.

1. Fix a free shared bit x. Compare returning x with tossing a fresh coin at the same place, first alone and then in a client returning the pair of x and the result. State the observation and allowed closing environments exactly.
2. Propose a finite basis for clients allowed to demand x before or after the piece. Explore packaging the environment and the result as one shared pair. Prove the encoding respects sharing, binding and labels for a small typed grammar, or demonstrate why fresh execution of the piece breaks it.
3. Include an ignored clause, a deterministic environment, an environment that waits and two calls reading the same x. Prove necessity and sufficiency for a useful restricted grammar or retain a separating context. Bound and document any enumeration.
4. Separate the claim about a fixed closure from quantification over all environments. No generated program, constructor-demand extension or imported substitution theorem.

## REP19

**Can reordering a finished branch change its bounded solver label?** Work from [REP10](reports/REPORT-REP10.md) and the baseline log solver. Study permutations without private-name changes. No dependency on the pending root-renaming work.

1. Identify how the real solver builds its columns and rows, chooses representatives and accounts for work. Produce two branches with equal maps and the same atoms by key but differing log order. Prove agreement of joint models and state how to transport a proposed point.
2. Compare the corresponding solver labels at equal work limits, including zero, the first success and one unit less. If the row order is canonicalised, prove that fact for the covered fragment and investigate alias orientation separately. Distinguish differences of printed names, chosen witness, label, cost and soundness.
3. Test compatible and contradictory logs, duplicate keys outside the hypotheses, a cycle and unused variables. Replay a changed witness against both original logs. Give a counterexample or invariance proof for one actual solver path.
4. Return the weakest relation justified for a client reading those labels. Do not change search, print order or store representation.

## V34

**Which validation decisions depend on environment settings after template construction?** Work from [landed V30](reports/REPORT-V30.md) and [V31](reports/REPORT-V31.md). Use a local fixture matrix and V31's experimental controls only. #524 retains exclusive ownership of production, its tests and boundary text.

1. Record the fixed expected declaration names, types and instances independently of the inspecting module. Inventory uses of conversion, transparency, elaboration and reduction in the baseline path. Identify separately what the kernel, the reader and the user-visible printer decide.
2. In sibling fixture modules import the same well-typed honest unit. Vary local reducibility of fixture aliases, notation, harmless binder changes, import order and resource limits individually. Only use supported local settings. Include the baseline's existing negative controls unchanged. No persistent modification to existing units or their environment.
3. Compare the literal statement, conversion result, body reading, validation stage and displayed reason. Include one semantically unchanged spelling that the inspector conservatively rejects. Verify that a failure leaves no state affecting a clean repeated read.
4. Return a matrix with exact options and a small regression suite that a later owner could run against the landed repair. Avoid any claim about the behaviour of #524 based on this baseline. No second checker, production patch, wider class or exception.

## I30

**Which tests are present on disk but outside the test build?** Own an offline inventory study under `scripts/i30/`. Use the baseline Lake configuration, `CleapTests.lean`, [CHECKS](CHECKS.md) and existing import metadata. Do not depend on the I29 tool.

1. Enumerate tracked test candidates and distinguish test roots, nested imports, generated examples, intentionally separate fixtures and measurement drivers. Define precisely what counts as reachable from each build or audit target. Direct mention in an aggregate is only one case.
2. Compare the transitive graph with the actual modules built or loaded by the relevant test command on an isolated copy. Report uncertainty when a build is unavailable. Keep build reachability, execution of a check and audit coverage separate.
3. Add local fixtures for a forgotten module, a transitive import, a commented-out import, an isolated negative test, a rename, a stale artefact and a new omission on top of an existing omission. Report baseline and introduced findings separately. Never edit live imports, pins or scripts.
4. Measure runtime and false positives. Recommend an advisory check only if the examples distinguish a genuine omission from valid standalone work. Leave any CI adoption to Tim.

## I31

**Where does kernel time go when checking many site values?** Work from [landed I26](reports/REPORT-I26.md) and [I26Flat](../Cleap/Bridge/I26Flat.lean). Restrict the experiment to flatness of call-free contexts. No dependency on I28 and no modification of I25's binding tactics.

1. Reproduce the values and list proofs at 8, 16, 32 and 64 sites. Compare dense, sparse and permuted paths. Separate lookup reduction, proof construction, kernel checking and total elaboration. Record heartbeat limits, timeouts, repeated medians and proof size with sharing.
2. Compare one alternative such as a balanced lookup certificate or partitioned proof. Prove the connection to the actual generated function on all paths, including the default beyond the proposed bound. An independent table that merely passes the same finite tests is insufficient.
3. Include an omitted final site, conflicting duplicate, wrong reversed path, product root at each end and Boolean data that is flat. Keep every unsuccessful case distinct from a proved negation. Compare conclusions and axiom profiles.
4. Report where any cost moved, whether the method adds declarations per definition and whether the measured savings warrant the complexity. Keep this a local performance investigation.

## Integration handoff

After the relevant work has landed, the coordinator compares M23–25 on identical keys, reports both overlap and proof cost, and checks the actual M20–22 interfaces before proposing a combined solver. Compare REP16–19 with the corresponding merged source and generation claims. Run V34's fixture matrix separately on the landed validator. Keep I30 advisory and compare I31 against both original and revised measurements before proposing shared changes. No report is a condition for any other initial assignment.
