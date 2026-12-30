# CA35 and CAF22

[Review](REVIEW-AGDA-CA34.md) · [Handover](HANDOVER-AGDA.md)

## Dispatch

**Seventeen independent starts** on [main through #1505](https://github.com/trbarbour/cleap/tree/7e6261fac493e606c37f0c6597398a549b8a5fa4). Prioritise A, B, D, I, J, N, P and CAF22. C, E, F, G, H, K, L, M and O can run alongside them. [Q–T](#after-landing) wait for named results. Claude chooses concurrency after checking local worktrees, branches and groups, including CA23L. Read this brief separately from the implementation base. No stacked PRs.

**Reserve one more thread for [CAU1](TASK-AGDA-CAU1.md).** #1505 put all nine [guide](GETTING-STARTED-AGDA.md) steps on one revision. Address Tim’s first obstacle first. Otherwise repeat the prose-only edits omitted in the last run, including deliberate mistakes, recovery and restoration before the later steps. Try the first run from a clean working directory on NixOS. Report store state and network assumptions. Record revisions, failures and elapsed times. Keep the first path short. CA35I owns a separate example and supplies no dependency for the tutorial.

All numbered work stays private. Use the [report links](REVIEW-AGDA-CA34.md) and landed sources.

- One worktree and build directory per study. For CA35A use only `agda/clients/CA35A/`, `agda/test/refused/CA35A/`, `agda/ca35a/`, `agda/caf3/inventory/CA35A.tsv`, `doc/reports/REPORT-CA35A.md` and `doc/trace/CA35A.md`. Substitute each code throughout. CAF22 owns only `agda/caf22/`, its report and trace. Use disposable copies for mutations.
- No pending study or sibling supplies code, expected answers, performance baselines or proof premises. Leave earlier studies, shared APIs, generator, format, policy, workflows, pin and coordinator files untouched. Use the [single queue](../CLAUDE.md#pull-request-integration) and [integration rules](CHECKS.md). Stagger full checks and reserve exclusive timing slots across streams.

## Acceptance

Connect proofs to the actual landed definitions. State coverage, initial decisions, fuel, order, multiplicity and status where relevant. Include a smallest negative control and a passing neighbour. If a conjecture fails, check the counterexample and prove the useful restriction. Record the base, file roles, commands, results, unresolved assumptions and CI-only checks.

Follow the [two audit classes](ARCHITECTURE.md#agda-audit-classes-and-strictness). Use safe Cubical-compatible checking with fatal warnings. No postulates, holes, unchecked recursion, primitive declarations, builtin bindings or provisional imports in audited code. Keep Strict in approved support. Import required builtins explicitly, including uses in dropped definitions. Inspect inventory proposals and actual import closures. Check refusal discovery and expected diagnostics. Run focused checks, `agda/caf2/run.sh roots` on new core roots relative to agda, the trace check and `CLEAP_AGDA_BASE=7e6261fac493e606c37f0c6597398a549b8a5fa4 agda/scripts/check.sh` on clean tracked sources. For later starts substitute the selected landed SHA.

For executable studies compare actual output with an independent model, inspect generated calls and count inner work with matched demand. Measure separately under normal optimisation, interleaving seven rounds after warm-up where practical. Measure peak live data separately with frequent full collections, including a sample near the end. Report startup, request counts, median and range, allocation, live-data method, raw samples and timeouts. Distinguish formal bounds from compiled behaviour.

## CA35A

Connect CA34Q’s derived bundle decisions to a settled client that actually accepts prior decisions. Prove agreement at every supply with CA34A’s residual loops, including row order, repetitions and status. Distinguish quick unknown, final cut and exhaustion. Show which generated route was used. Include depth zero at x = 1 and 2, target 4 versus 7 with z bounded by zero, and a case where settlement visits a skipped subtree. Do not invent a preset operation on the installed Client.

## CA35B

Build a typed interpreter for a small source question language over bundle. Separate relative questions, absolute questions with a settled positive bound and a branch-local value exclusion. For the last, compare an explicit guard on the chosen branch against filtering the complete row model before projection. Give a counterexample to global name substitution. Determine what survives at cut fuel and whether hidden assignments can be reconstructed from result pairs. Never silently weaken an unsupported question.

## CA35C

Exercise CA34B’s site description on a three-draw chain whose third bound depends on the second. Derive names and prove the depth interpretation at every supply on a supported fragment. Include a zero intermediate bound and two branches sharing a depth. Refuse a question that uses a bound from the wrong branch. Record any form-specific proof still written by hand.

## CA35D

Prove the [empty-triple certificate](REVIEW-AGDA-CA34.md#a-stronger-stopping-test-from-the-same-ledger). For every four distinct blocks require a certified empty pair or triple. Read exact intersections or sound inferred zeroes from a CA31D ledger. Return the number, missing data or a specific uncovered quadruple. Prove every old positive CA34H certificate suffices on the same ledger. Check the three-bit enumeration, a triangle with the full cube, four identical blocks and a quadruple with all triples nonempty but no common tuple. Report extra exact answers over the ordinary client as well as extra certificates.

## CA35E

Give a short, checkable certificate for a contradictory cycle of equalities and inequalities in one joint block. Include fixed bits via a distinguished constant if useful. Show soundness after CA27F’s renaming, with hidden names kept separate. For x = 0, x = y, y = z, z = 1 produce a refusal of membership, while z = 0 permits a tuple with identical proper counts. Compare construction and checking with a full joint solve. A failed search for a cycle licenses no claim of emptiness.

## CA35F

Test reuse of solved conditions for the fourth intersection. Restrict the fourth block’s visible constraints to a solved triple, carrying equal, flipped and fixed positions and hidden names correctly. Prove the resulting count equals a fresh four-way join or give the precise supported fragment. Compare total work with CA33E’s escape after paying for all preparation. Include conflicting signs, repeated positions, a zero triple and a case where reusing the largest input is wasteful.

## CA35G

Give CA34G a lazy lower-bound refinement with an explicit triple budget. First obtain shared lower and certified per-term upper bounds. At each step retain the better lower bound per term. Prove enclosure, monotonicity, no duplicate charge for a shared triple and deterministic split grants. Include the cases where separate lower bounds regress and compare actual solves and live storage with all-at-once refinement.

## CA35H

Prove that the observable verdict of CA34S’s incremental certificate matches a fresh CA34H check at reachable checkpoints. State exactly which observation is comparable when one walk can name a different obstruction or missing question. Test split grants, a late zero, wheel and refused case. If full equality fails, give a smallest counterexample and prove agreement on the resulting count where applicable.

## CA35I

Use the installed Saved.Driver with a third query family based on CA19F’s bundle. Show the minimum client-specific code and the program identity required by the actual Saved interface. Compare one uninterrupted result with stop, print, reopen in a new process and completion, including a cut, changed bound, different program and insufficient replay. Preserve the existing wire format. If bundle lies outside the supported query language, isolate the first unsupported construct and check a faithful restriction.

## CA35J

Add one-response recovery over CA34J’s owner. For a retry of the identical immediately preceding accepted command return the saved reply and current handle without spending a grant. Reject a changed payload with the same old handle and an older replay. Test a lost final reply, a pause and a refusal between attempts. Prove agreement on the accepted history under single-owner sequencing. Bound retained replies and report bytes separately.

## CA35K

Take CA34K’s payment law through a second source of questions without changing CA34S. Use a private queue of candidate triples from overlapping four-block groups. Prove that deduplication up to permutation survives arbitrary interleavings with the primary solver, even when an earlier zero makes a queued triple free. Check repeated membership orders, partially known questions and split credit. Measure wasted queue reads.

## CA35L

Study normalisation of CA34L wishes under changes of index version. Determine when an old normal form can safely be reused on extension. Prove the permitted transport or invalidate it and recompute from the original wish. Test whether an undrawn key can become significant under a legal extension. Include a sibling release and a stale version. Compare the number of actual places freed and the work of normalising eagerly and on demand.

## CA35M

Extend CA34M to pages that stop at an answer quota as well as a transition cap. For a known finite transition trace derive the actual last start and the necessary replay reserve. For an unknown trace prove a conservative bound or state what is unbounded without a command cap. Compare two traces with the same length and different early answer density. Keep room and exhaustion separate.

## CA35N

Index the first occurrences of CA34T’s places to remove the quadratic writer scan. Prove equality with its version-3 writer, including exact order of first occurrences, repeated places with different ranks and misses. Use a structural key with a proved correspondence to `same-place`. Compare all-distinct and repeat-heavy inputs through at least 1,024 entries. Report key construction and live data. No new format.

## CA35O

Add an independent work limit for checking rows of refused replies in CA34O. Charge inspection before a row is forced and include look-ahead. Prove that stopping on work exhaustion preserves the last verified prefix and all previous budgets. Test a succession of wrong final flags, an overlong answer, a valid short final page and zero check work. State separately any costs of the policy and producer.

## CA35P

Complete CA34P’s experiment in a private copy of the installed route. Prove a target with evidence of `numᴸ n` contributes no keys. Skip just that traversal, preserving key order, quick status and final outcome. Keep the existing path for computed values. Include no package, zero, a genuine computed target and large amounts on small draws. Compare route-only, gathering and full calls. Bound the slow baseline, and separate large targets from large draw bounds.

## CAF22

Observe completed eleven-job runs after #1496. Compare with CAF21 §10’s corrected replay at matched sizes. Measure longest shard, retries, runner minutes and peak memory where observable. On a private copy time whole Agda processes around CA12F.Cases, CA33T.Controls and repeated CA30E.Controls imports. Distinguish a silent proof from time attributed to its last printed import. Give an observation threshold and one measured proposal. No live dispatch or workflow changes.

## After landing

Pin fresh main containing the listed results. Inspect the exact statements first. If a premise failed, restrict to the proved domain or document the obstruction. Keep the same private paths and acceptance criteria.

- **CA35Q after A and B.** Compare relative presets and branch guards in one user-level caller. Show the smallest divergence, document unsupported requests and prove that the reported results have the advertised meaning at the selected fuel.
- **CA35R after D and E.** Add verified cycle obstructions to the static certificate for quadruples even where all triples are inhabited. Compare certificate size, generation and checking against solving the fourth intersection directly. A nonempty fourfold intersection must still block the multiplicity-three rule.
- **CA35S after D and K.** Integrate the triple certificate with a resumable ledger, trying known zeros first and explicitly budgeting further probes. Prove no repeat payment, split-credit equivalence and fallback to the original bounds. Measure cases where the ordinary bounds finish sooner.
- **CA35T after N.** Test canonical reading of the private version-3 format. Characterise what round-trips byte for byte, exhibit accepted noncanonical duplicates and unused entries, and prove a private normaliser preserves every decoded result and miss. Keep the current decoder’s acceptance unchanged.
