# Claude Code · Lean and integration after #476

24 December 2026 · [Review](REVIEW-LEAN-THROUGH-474.md) · [Reference revision](https://github.com/trbarbour/cleap/tree/7cf5eb339700127d7520926941aea11880da69e2) · [Dispatch](STREAMS.md#lean-after-476) · [Delivery rules](STREAMS.md#delivery-for-each-lean-assignment)

## Common brief

All eleven assignments can start independently on current main containing #476. Use one owner, worktree, branch and PR per assignment. Record the actual base and relevant differences. The coordinator checks for existing work first. Start V31, M17, M18, REP8 and I25 first if resources are scarce. Schedule heavy timings separately on a shared host, including Agda runs. Development, proof and review need no such lock.

For step S own new modules `Cleap/Bridge/S*.lean`, `Cleap/Tests/S*.lean` and optional `scripts/s/` with the lower-case code for s. Use task-specific namespaces and fixture names. I27 owns only its scripts directory and documents. Each owner supplies `doc/reports/REPORT-S.md`, `doc/trace/S.md` and the required audit records for their additions. Follow [CHECKS](CHECKS.md). Keep common list and import additions minimal. No other edits to shared files. Run the applicable checks on tracked files, including the Lake build with repository options for Lean work. Report any check left to CI.

Use the landed modules directly. No imports, cherry-picks or generated inputs from a sibling branch. Prototype in downstream modules, or on disposable copies with a committed reproducible driver if a generator must be changed to measure it. Keep the production generators, solver, G3 policy, registration order, public interfaces, existing pins, CI and integration rules unchanged. Preserve Lean 4.36.0, L13, D29 and stricter local axiom limits. Inspect generated proof profiles. Do not use native evaluation as proof. Test registration, mid-command failure, rollback and retry for any emitting command.

For each acceptance criterion give a declaration or reproducible test, the observed result and remaining trusted inputs. Separate quantified proofs, finite controls, external calculations and performance estimates. If a target fails, isolate the smallest obstruction and prove the useful restricted result. Record any difference from the brief explicitly. Never adjust a fixture to hide a failed comparison.

## V31

**Can the filter validator fix what its obligation and writers mean independently of the caller's environment?** Start with [V30](reports/REPORT-V30.md), [its harness](../Cleap/Bridge/V30Tests.lean) and [the current policy](../Cleap/Meta/PairTarget.lean). Own the two repairs as one experiment. Keep every production check in force.

1. Build a test-only validator that requires the obligation's fuel, level and matcher arguments to be the designated constants at the intended type and instance. State exactly which wrappers and binder renamings are harmless. Inspect the whole application including implicit parameters. A name occurring somewhere inside a coerced expression cannot establish directness.
2. Prepare the writer templates in a separate defining module before later notation, macros or instances. Instantiate only the required names and parameters. Cover the call arm, matcher, remaining level arms and both fuel arms. Record the free inputs, resolved instances and universe arguments. Verify the comparison still reads the actual candidate bodies and sites.
3. Run the two repairs independently and together, with current checks as an independent baseline. Test all admitted units, harmless spellings, all three V30 boxes including the double read, the newer list instance on a generated unit and matcher, changed syntax interpretation, a wrong target, stale evidence across imports and depth exhaustion. Report the first rejecting stage. Preserve a well-typed mutant that gives the right values but repeats an invocation.
4. State an inclusion result for the exact fragment modelled. Identify the premises of `accepts_of_alike` still discharged by testing or trusted code. Return a proposed correction to the G3Policy comment and Q25 trust account in the report. No retirement of checks, second class or broader exception.

## M17

**Do the two searches compose at the proposed budget?** Own the empirical combined Lean finder and replay. Use [M14Find](../Cleap/Bridge/M14Find.lean), [M15Sum](../Cleap/Bridge/M15Sum.lean) and the [independent calculation](REVIEW-LEAN-THROUGH-474.md). Keep experimental successes and diagnostics alongside the old reply. M18 owns formal changes to reply semantics.

1. Preserve old positive replies and their certificates first. On eligible unresolved requests with `freeN`, try checked guard sums after the table. On remaining requested values with `valueClash` and a readable equation, try the two equation rows as well. An old exact miss for the old value rules must reach this experiment. Apply `valueSumOk_excl` only with totality. Never answer an any-result request from a single value's exclusion. Scope the pilot to the standard checker and identify other paths explicitly.
2. Reproduce the M15 residuals independently of the table first. Key by set, index **and value**. Run last-pivot elimination alone at 200 and 500 rows and cumulative combinations with magnitude limit 10⁹. Compare 829 hits, 52 completed misses and 19 stops at 200 against 842, 58 and zero at 500. Check every vector in Lean on reconstructed rows. Include A:12374 at 0 and A:18771 at 0 and 3 without supplied vectors. Compare with the 839 recorded sums, eleven witnesses, two case proofs and the cycle. Treat the numbers as predictions to test.
3. Then run the actual combined path over A–C, all 100,000 requests for 0 and 3, and the guards-only E baseline. Compare counts and IDs after each stage, retaining the 101 E pair successes and the twenty guard wins missed when equation rows were added. Investigate any deviation from the 194 and 329 incremental guard wins. Cross-tabulate old exact misses, changed certificates, newly resolved requests and stops. Check disabled rules, both orders, `pinned`, `chased`, an unread equation and a satisfiable request. Keep M16 rounding out.
4. Measure compiled and kernel time separately, repeated pair work, peak memory and the worst stops. Include E:197, E:338 and E:341 only under resource limits. Never try the unbounded stress run. Return a reproducible summary and small replay fixtures, plus the recommended limits and any reason to abandon them. No claim of completeness on a miss.

## M18

**When can the checker still say that no rule applies?** Own an isolated proof model of the [table interface](../Cleap/Bridge/NegTable.lean) and an executable comparison against [M14](reports/REPORT-M14.md) and [M15](reports/REPORT-M15.md). Use supplied vectors and tiny fixtures. No dependency on the M17 corpus.

1. For a fixed certificate language, prove the old success and absence preservation laws of a retry and analyse `exactAt`, `absentExact`, `listAll`, `listExact`, gaps and coherence separately. Pin the empty-table exact miss. Trace a lost internal flag through to the displayed status or prove why the client cannot see it. Compare requests with and without all roots listed.
2. Extend a local certificate language with one checked value sum. Use `chased_exact` to refute naive reuse of old exactness. Prove a sufficient replacement using the old settled condition and either a genuinely unread equation that the check rejects or `noSum_exact`. Show the role of enabled roots, the precise input and the requested value. A budget stop alone proves no negative claim.
3. Preserve first successful certificates while recomputing the set of applicable roots where requested. Exhibit a later root that would lose its turn on in-rule insertion. Test both orders, hints, a supplied checker with weaker exactness, a successful request with another applicable root, and both kinds of miss. Separate an incomplete listing from an incorrect assertion of completeness.
4. Give a decision table and Lean proofs for the strongest supported claims. Include a design for reporting limit, pivot and required work without changing proof-relevant status. Identify any unavoidable change to text, inventory or public contract. Leave actual rule registration to a later decision.

## M19

**Can the command certify a success without repeating the search in the kernel?** Own a downstream proof-producing replay experiment against [NegTableGen](../Cleap/Bridge/NegTableGen.lean). Work from existing M14 and M15 examples. Keep the command's selection policy and `addGenTheorem` unchanged.

1. Identify exactly which current theorem requires the search to reduce. Separate validity of one witness from the assertion that it is the first, that a listing is complete, or that no proof exists. Give the strongest theorem obtainable by checking a supplied certificate alone. If the existing statement is stronger, retain replay of search for that part and label the weaker experimental statement clearly.
2. Reconstruct the request, enabled root, scope, row order, dimensions and signs from trusted inputs. Replay one guard certificate and one value exclusion with its totality premise. Test a changed value, environment, table, guard and root, a negative multiplier where forbidden, a short vector, stale evidence and a valid later certificate that loses priority. Accept a reused vector only if it independently checks for the new claim.
3. Compare ordinary search replay and direct checking on the same successes and a miss. Record proof size with and without sharing, search cost, registration and kernel time separately. Include the emitted theorem type, audit records and rollback after registration failure. Return a recommendation identifying which commands could benefit without changing what they promise.

## REP8

**Follow an actual written match from syntax to proof.** Combine [REP7Read](../Cleap/Bridge/REP7Read.lean) and [REP6Follows](../Cleap/Bridge/REP6Follows.lean) in a new experimental block command. Keep existing commands as controls.

1. Add exactly one exhaustive match on a known Boolean pair whose arm returns a bound field. Specify accepted patterns, wildcard handling, shadowing and refusal positions. Record both binder positions, source offsets and the matcher occurrence before lowering to a projection. Maintain a syntax-only reading independent of the declared body and generated lift.
2. Extend the text-to-candidate theorem with the precise origin uniqueness premise. Compare the declared binding structure independently. Tie the actual generated matcher and arm to the recorded occurrence, derive the five `Reads` equations at zero and successor, and prove the query follows the recovered candidate at every level at the root. Name any residual trusted step.
3. Run both projections on a choice inside a pair and a choice of pairs. Check unused choice, shadowing, swapped fields, changed labels, a macro that changes declaration meaning and a substituted matcher. Freeze expected places independently. Separate parser refusal, correspondence failure, proved mismatch and incomplete search. Preserve the hole-at-zero boundary. Refuse nested matches, captures and constant arms by name.
4. Verify the helper and final theorem register together, with retry after an injected failure between them. Report how to distinguish several matcher occurrences later. No generalisation of the production syntax.

## REP9

**Which observations suffice when a client can demand a constructor and continue?** Start from [REP5](reports/REPORT-REP5.md) and [REP3](reports/REPORT-REP3.md). Own a local source semantics only. Use closed finite pairs of bits, shared once at the outer binding.

1. Define a typed client operation that forces the pair constructor, ignores both fields and continues in the same state. Distinguish this from returning a constant immediately. Give operational equations for waiting, success, event order, alternative consumption and memoised demand. Prove conservativity for the old fragment and an evaluator simulation for the extension.
2. Test a finite family of sequences of constructor, first-field and second-field demands. Allow a stop after any prefix. Include constructor before and after a projection, both field orders, repeated demands and a continuation branching on a bit. Prove any deletion of a repeated demand preserves the full observation. Do not assume that a prefix can be reconstructed by erasing events from a completed run.
3. Prove necessity by definable clients and sufficiency for the named grammar. If the proposed basis fails, give a smallest separating pair and a restricted theorem in both directions. Reuse the diagonal and `needs_backward` controls, and compare unique places with two coins at one place. Give the search bound and minimality criterion for finite examples.
4. State what remains for a fresh invocation, nested products and generated programs. No claim about unknowns, recursion, search order or budget from this theorem.

## REP10

**Can a branch change its map representation while keeping its log?** Use [REP4Map](../Cleap/Tests/REP4Map.lean) and [REP4's limits](reports/REPORT-REP4.md). Own a branch model and a one-step comparison. Keep the runtime store unchanged.

1. Define joint satisfaction using the actual map and `AtomLog.AllTrue` at one valuation. Start with the same visible unknowns on both sides and explicit well-scoping. Define the observation of rejection, cut and each successor. Say whether order, multiplicity and printed representatives are visible.
2. Prove preservation for adding a shared, well-scoped binding list and for appending a common atom under the hypotheses needed by each. Test whether joint agreement alone suffices for operational refusal when the log already rules out all models. If it fails, give the obstruction and a stronger usable relation. Distinguish two empty model sets from identical operational outcomes.
3. Connect the relation to one real branch transition or a proved restriction of it. Check both directions of an alias, equal marginals with different correlations, equal maps with different logs, an inconsistent addition and an unexamined sibling. State how every resulting branch is accounted for. Include a private-name collision example before proposing a hiding rule.
4. Return a client theorem or precise limit on replacement, with a list of conditions required to iterate the single step. No general solver completeness or migration claim.

## REP11

**Which of REP5's four tests can a generated client actually observe?** Work directly from [bits_iff](../Cleap/Bridge/REP5Basis.lean), REP1–3 and the landed REP6 command. Use local manually specified terms and independently fixed origins. No new syntax or dependency on REP8 or REP9.

1. Build four actual queries for a closed pair of bits. Return the whole pair, take each projection, and bind the pair once and return the second bit before the first. Prove that the reverse test shares its scrutinee. Include a version that allocates it twice as a negative control.
2. For each query construct its own source comparison, with the strongest available all-level proof. State a conditional transfer lemma listing the four premises, precisely what the generated observer reveals, and in which direction it implies or follows from source agreement. Check whether waiting places and unused alternatives survive. A single whole-result proof gives no automatic congruence.
3. Use REP5's independent witnesses, especially two coins at one place. Determine whether their labels are representable by real generated sites or require a separate place map. Include the diagonal pair and a deliberate exchange of places. Where a witness is unrepresentable, show why and give the best expressible control. Preserve any example exposing less information on the generated side.
4. Compare a complete round and a truncated round. Make any equal-budget statement depend on its own reached-step premises. Report a matrix of source theorems, generated proofs and observations still beyond the bridge. Do not infer all generated contexts from four generated queries.

## I25

**Prove a shared binding once.** Use [I24](reports/REPORT-I24.md) and [its measurement driver](../scripts/i24/measure.lean). Own only the repeated-binding experiment. Keep the existing flatness proof and registration checks fixed.

1. Capture a baseline for the six evidence proofs on the shared, right-nested and complete-tree families. Show where substitution first duplicates work. Prototype preserving the binding with a local lemma, or memoising only goals whose local dependencies are accounted for. Demonstrate one proof first and then measure the other five, listing any that still expand.
2. Justify reuse across contexts. Distinguish binders with the same spelling, types, local instances, supply paths, environments and unresolved metavariables. Keep a shared computation distinct from two calls of the same code. Test capture, shadowing, unused bindings, the three Q16 controls and a failed proof followed by a clean retry.
3. Compare statement, accepted inputs, generated declarations, origin records, axiom profiles and negative diagnostics. Measure visits and reuse as well as proof size, construction, registration, kernel time and memory. Compare 8, 10 and 12 shared bindings with timeouts and repeated interleaved runs. Give the smallest change worth carrying to production and identify any shifted costs. Do not change `addGenTheorem`.

## I26

**Prove `ctx_flat` without splitting on every site.** Own the many-site experiment from [I24 §4](reports/REPORT-I24.md). Leave binding reuse and registration as in the baseline.

1. State the exact current proposition and its connection to the emitted context lookup. Design a computable test on the site list and prove the implication required by typing. Prove equivalence if claiming a replacement decision procedure. Account for order, missing keys, shadowing and defaults. If duplicates are forbidden separately, keep that check independent.
2. Instantiate the theorem against actual generated tables in an isolated driver. Test empty and singleton tables, a non-flat entry at each end, a duplicate with conflicting types, rearranged independent entries, a wrong key and a stale table. Preserve the existing rejection stage where possible. Explain any conservative refusal.
3. Compare `right` 8/16/32 and `full` 4/5/6 with the shared family as a control. Separate splitter generation, list computation, typing, registration and kernel time. Recheck generated statements, audit profiles and rollback. Report repeat counts, median and range, proof sizes, timeouts and whether cost moved elsewhere. Keep any alternative to the production typing tactic in the trial.

## I27

**Could one Lean and one Agda PR safely share a run?** Offline study only. Read [round 3.17](integration/merge-log.md), [CHECKS](CHECKS.md) and [the integrator](../scripts/integrate.py). Use recorded events and disposable local repositories. No live queue operations, pushes, workflow dispatch, changes to routing or reuse of verdicts.

1. Define eligibility from two independently reviewed heads and one fixed base. Require disjoint paths and dependencies. Exclude shared policy, scripts affecting checks, workflow, toolchain, generated-list or integration conflicts. Preserve ordinary authorisation, readiness, fairness, a red-main stop and all current exclusions. Explain which current Lean-only pairing rules would need an explicit new decision.
2. Model a candidate binding both heads, base, combined tree, reviews and required suites. Verify both full suites would actually run for the candidate. Describe a single atomic landing compatible with repository protections, including attribution and PR closure. If it cannot be established, return that blocker. Two ordinary sequential merges are inadmissible.
3. Use deterministic tests for movement of each head and base, changed review, skipped or cancelled suite, missing evidence, conflict, partial failure, duplicate delivery and restart. Only a fully checked unchanged candidate can succeed in the model. Fall back to independent checks after failure. Never transfer a combined verdict to either component.
4. Replay the round against serial service. Compare an optimistic bound and a conservative schedule including readiness, conflicts, runner contention, overtakes, retries and the cost of a failed pair. Give wait distributions, runner minutes and sensitivity to missing timestamps. Avoid assuming that the two streams can always be paired. Recommend a small trial with explicit stop conditions or decline it. Tim decides any live trial.

## Coordinator handoff

Review each completed PR as it arrives. One integrator selects and refreshes only the front PR. Use local trial merges to identify real list conflicts early. Regenerate and inspect sorted inventories on the selected combined tree. Apply [the existing gates](../CLAUDE.md#pull-request-integration) to every landing. I27 changes none of them.

After related reports land, compare M17's successes with M18's exactness conditions and M19's replay claims. Compare REP8's origin evidence with REP11's observer coverage and REP9's extended grammar. Compare I25 and I26 against their unmodified common baseline before estimating any combined gain. Keep V31's trust account and REP10's branch laws separate. Record any disagreement, omitted controls and decisions for Tim in a joint review. No automatic production adoption.
