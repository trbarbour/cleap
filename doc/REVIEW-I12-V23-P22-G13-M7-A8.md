# CLeaP design review through PR #328

22 December 2026 · [main at 41ac9d7](https://github.com/trbarbour/cleap/commit/41ac9d7512f1c9ce1cd50110345557d3ee353bf4) · Since #316

## Judgement

The most valuable result of this round was a wrong answer. A source expression that should have shared a coin could return 1 by adding two independent tosses. Two accounts of the program agreed. Both started too late to see the mistake. [#321](https://github.com/trbarbour/cleap/pull/321) repaired the declaration boundary. This is a strong reason to continue with the typed representation in V23, and to keep a test that starts at the user's syntax even when the two accounts agree everywhere.

I would authorise a **narrow production transition for the filter class in stages**, with the supply check fixed and tested first. I would also take M7's value-free exclusion and A8's named refusal now. I would defer the general branching solver and the Fibonacci transformation. Both need a statement about which alternatives are represented before their implementations can be judged.

| Work since the [briefs in #317](https://github.com/trbarbour/cleap/pull/317) | What users can rely on | Boundary to retain |
| --- | --- | --- |
| #320, #321, #324, #326 | Better preservation of sharing, identity of returned functions and location of refusals | V23 runs alongside production. Production still refuses the filter case. |
| #322, #323, #327 | More generated graph equations, point decisions, witnesses and checked exclusions, including guarded maxima | A graph, a decision at one input, a complete search and a generated key proof are separate achievements. |
| #325 | Unread private bindings and a precisely delimited step by two | Demand, sharing and fuel still matter. |
| #318, #328 | Per-commit tracking on main, concurrent builds and bounded retry counts for reads | The benefit of speculation remains an estimate. #319 was a disposable trial. |

This is a source and evidence review of the six reports, selected Lean declarations, regressions, integration scripts and recorded runs. I checked the build logs for #323 and #322 directly. I did not run a fresh Lean build or reproduce the full census. Counts below refer to the reports' snapshots.

## 1. Preserve occurrences across elaboration

### [V23](reports/REPORT-V23.md) P1–P3 and [Q16](trace/Q16.md)

**P1 is done for the surface declaration path.** In `(fun r => add r r) (f k)`, substituting the argument twice preserves an ordinary deterministic reading. If the recursive call allocates a choice, the result set can grow from {0, 2} to {0, 1, 2}. Multiplicities are immaterial to that counterexample. [Surface.lean](../Cleap/Meta/Surface.lean) restores marks on recursive arguments before declaration and checks the declared skeleton against the intended body. Keep both. The check should survive even if a future Lean version makes the marking unnecessary.

There are three useful comparisons here. A source regression checks the intended answers. The skeleton check catches a changed binding structure even when the example happens to return a constant. The arm comparison checks emission after elaboration. Each can pass while another fails. Keep the [recursive and mutual examples](../Cleap/Tests/Q16.lean) across toolchain upgrades. Document that `logic_narrowing` of an existing declaration starts from what Lean stored. It cannot recover how often a subexpression occurred in lost syntax.

**P2 is a prerequisite.** In the polymorphic list level the third argument is the continuation. The positional check can miss two independent calls at one supply. [V23Tests.sameSite](../Cleap/Bridge/V23Tests.lean) demonstrates a validator gap. I found no evidence of a wrong answer from this gap on the current generation path. Read the binder from the level telescope, counting implicit parameters, then use that position at the fully applied occurrence. For the proposed class require a unique, understood supply slot. Distinguish a genuinely supply-free form from failure to recognise a level that should have one. Keep the reader independent of the lifter's account.

Make the first change with G3 still in force. Run the production supply check directly on the bad fixture so that an earlier refusal cannot make the test pass. Include a good polymorphic call, a shifted implicit parameter, a nonliteral site, two independent calls at one site and two reads of one bound call. The last two must differ.

**P3 should follow in two observable steps.** First move the typed arm writer into the production dependency graph with the old refusal policy intact. Keep the independent reader and compare against the previous writer on the same input. Then enable [decideUnit](../Cleap/Bridge/V23Class.lean) for the class, recompute the evidence for the current unit and discharge only the specific G3 obligation. Continue through all remaining checks. A stale theorem, changed table, unreadable arm or failed comparison must withhold the exception. Test a unit with valid occurrence evidence and a separate failing check. Avoid making production import a test corpus to get the decision procedure.

[once_sound](../Cleap/Bridge/V23Term.lean) and [Made.disjoint](../Cleap/Bridge/V23Rec.lean) connect runs to sites and independent calls to disjoint supplies under their hypotheses. The connection from user intent to the typed term and preservation through compilation still require trust. Seven matching arms out of eight include only **one** non-fixture program, `List.filter`. The nested match is an excellent permanent refusal test. Turning a second selection into a known constant may preserve values, yet change the operations that are run. Require a separate preservation argument before admitting that optimisation. Delays have only term-level tests here.

For `zipWith`, accept the constructor-indexed continuations in §8 as a design exercise. Require the Boolean instance to embed unchanged, preserve unused binders during comparison, and test a failing second list on a path where the first is empty. That example detects a change in demand which examples on total lists miss. Keep this outside the filter switch.

### [P22](reports/REPORT-P22.md) Q24 and Q25

Adopt both with explicit scopes.

* **Q24** uses scrutinee text and an ordinal for display only. Pretty printing, truncation and changes of notation must never invalidate a proof or identify a site. Test two different long scrutinees with the same displayed prefix. If necessary distinguish them by source position or an ordinal among displayed collisions.
* **Q25** uses the producing call for a returned function. Preserve an existing argument origin for a verified direct forwarder. Keep a fresh call identity for an unnamed inline argument or an unrecognised forwarding match. This can lose an acceptance, which is preferable to conflating independent results. It says nothing about extensional equality of functions.

The marked elaboration is rolled back. The final unmarked body is the one that matters. Keep the independent body reading and the swapped-result mutant. [W11](../Cleap/Bridge/V23Calls.lean) adds the missing direction of the comparison, including multiplicity. The report finds 69 sites in 821 recorded bodies with agreement on identity. None belongs to the filter class. Since paths are relative to scopes, also try exchanging two origins at the same relative path in distinct scopes. A multiset of paths alone survives that mutation. Check the scope and origin association as well.

There is a specific reason to do this before treating W11 as general evidence. [P22Tests.agreement](../Cleap/Bridge/P22Tests.lean) takes `uses.find? (·.path == u.path)` for each record. W11's `onlyIn` erases paths with multiplicity, but that does not make the identity matches one-to-one. For records (p,A), (p,A) and readings (p,A), (p,B), the counts agree and the first A can be consulted twice. This is a limitation of the comparison, with no demonstrated production miscompilation. Either establish uniqueness on the actual comparison domain or match each use once by a scope-qualified key and reject ambiguity. Add a synthetic duplicate-path test even if today's census has no collision.

## 2. What the relation establishes

### [G13](reports/REPORT-G13.md) P1 and P2

The fixed table advances from 22 to 28 of 40 representatives with all columns filled. All six gains are pairs. This is a good regression measure, with no statistical interpretation. The most important change is the reuse of the registered source theorem after reconstructing its statement and checking applicability of `joint_of_noGuard`. Keep the original theorem and the derived joint theorem separately inspectable. A hand proof meeting the same contract is as useful as a generated one.

The [point solver](../Cleap/Bridge/G13Solve.lean) recovers private values from fields and checks the remaining equations and guards per alternative. A private number absent from one alternative can be arbitrary there. A number read by a guard but unfixed by fields can require genuine search. Preserve the named refusal or delegate the residual conjunction to a checked solver. The skipped-guard mutant at (2, 1) is a useful permanent test. Fuel exhaustion remains an implementation error or an inconclusive reply.

* **P1 — start with the three numeral cases.** Give a constant field an equality check with no new unknown. Test two equal constants, unequal constants, a shared deterministic successor and an inconsistent guard. Handle the four other pairs by cause. A ground guard needs evaluation, choice before construction needs branch correlation, a demanded failed binding needs demand evidence, and a root failure needs an empty relation even though no pair constructor survives. A dummy field variable would obscure all four cases.
* **P2 — proceed independently.** Generate goodness, typing and discovery for the empty private context. Include the failing program. Being well formed must not require exhibiting a result. For the remaining two public number cases isolate the non-reflexive side condition and prove weakening or input independence where it holds. Preserve the public input in the interface, as A8 does.

### [M7](reports/REPORT-M7.md) P1–P4

G13's maximum gives the right test of M7. The two guards occur on opposite sides of a disjunction. With upper bounds 3 and 9, 5 is possible through the second side. Putting both comparisons outside the choice forces equality and loses that answer. With both bounds 3, each side separately excludes 5. Fixing the returned number reduces each side to feasibility for the rest. This explains why a fibre enumeration is unnecessary.

The implementation respects a crucial asymmetry. Inconsistency of a subset refutes the whole conjunction. A solution of that subset is only a candidate until checked against **every** guard and the result. [least_decides](../Cleap/Bridge/M7Any.lean) requires a total environment, guards passing `oneNeg`, a sum body and a search that did not remain climbing. The 103 of 105 leading guards in the test corpus that fit the class establish neither termination nor completeness for arbitrary queries.

**P3 first.** [lines_iff](../Cleap/Bridge/M7Alts.lean) is pointwise in the result. Given any alleged total result and its derivation, obtain the witnessing line and apply that line's impossibility proof. This constructs a value-free refutation without deciding an infinite set of outputs. Recompute the lines, check full coverage and attach a `guardsClash` to each. A clash need not read the result expression. One surviving undecided line prevents this negative conclusion. A checked witness on any line settles existence. Preserve the distinction between ruling out one value and ruling out every total value. Test a shared choice read twice, an omitted side, and a side whose guards clash but whose result reader cannot help.

**P4 in parallel with P3.** Extend the key proof traversal through a guarded side while retaining its branch context and the identity of choices bound above it. Exercise `maxF`, `exchanged`, `max3` and the earlier `maxLo`. Alter one guard and exchange the sides with their guards left behind. Require the old proof to fail where the obligation changes. Existing graph and answer proofs stand on their own. Report the key column separately until generated.

**P1 — accept a narrower theorem and change the proposed bound.** Unit coefficients alone do not define differences. For example, `a + b ≤ c` has unit coefficients and passes the one-negative test but has three variables. Even for differences a bound on a value is different from a bound on the number of worklist updates. A reversed chain of zero-weight edges can take several passes to propagate a single lower bound of 1.

1. After substituting public inputs, recognise constraints of the form `x ≥ y + d` with signed offsets, allowing a distinguished zero node. Add zero-to-variable edges of weight 0 for naturals. Encode upper bounds as edges back to zero and retain ground contradictions.
2. Use synchronous longest-path relaxation from zero. With N vertices including zero, simple paths have at most N−1 edges. In the absence of a positive cycle deleting cycles cannot decrease weight. Check for improvement on the next round, including any demand to raise the fixed zero. Prove the invariant for this schedule before translating it into fuel for another implementation.
3. Return an assignment checked on the original guards or an ordered cycle of indexed edges whose endpoints join and whose weights sum to a positive integer. Adding its inequalities yields a constructive contradiction. Include the natural lower bounds in the checker. Test a zero cycle, `a ≤ b, b + 1 ≤ a`, an impossible upper bound and a cycle with a long outgoing tail. A vertex still rising can be downstream of the cycle.

This gives a small independent negative checker. The present short clash certificate replays the search. Keep it for the broader [one-negative class](../Cleap/Bridge/M7Least.lean), where the difference proof does not apply. Never convert an exhausted budget into a negative answer.

**P2 — require a cover before claiming completeness.** For `2 ≤ a + b` with both numbers at most 1, raising either alone by the entire deficit misses the only solution (1, 1). There need not be a least solution without the upper bounds. For a deficit D at the current lower bounds, an exact finite cover for this guard raises the two bounds by i and D−i for each i from 0 through D. Every satisfying extension dominates at least one such pair. Prove that fact, then split intervals lazily if D is large. Other guards can trigger further splits. Use fair exploration and require a checked closed tree for refutation. Start with witness search if necessary. A finite split at one node does not establish termination of the tree.

## 3. [A8](reports/REPORT-A8.md) and the cost of sharing

The distinction in [A8Unused](../Cleap/Bridge/A8Unused.lean) is worth carrying forward. An unread binding can remain undefined for a derivation. Removing a vacuous existential from a readable graph in both directions requires an inhabitant. The explicit witness matters for future empty sorts. Preserve the environment and supply roots of later bindings, including inside another binding's value. A guard or one live arm can make a binding necessary. The newly accepted G4 mutant is a reason to keep testing its *own* equation even though its old refusal has gone away.

For step by two, [the bridge](../Cleap/Bridge/A8RecTwo.lean) relates the two generated levels to direct iteration using a state bit. [The source equivalence](../Cleap/Source/RecursionTwo.lean) connects this to the adjacent pair. The two-level cost of the recursive step belongs in completeness accounting. It is no general runtime bound. This is a sound separation of concerns. The missing readable graph and restrictions on the step still matter to users.

* **P1 — do now.** Detect a call at `succ n` under the double successor in the lifter, before generated termination errors. Identify the offending call and the supported predecessor in source terms. Test it alone and alongside a call at n. Explain that the current translation cannot justify that shape.
* **P2 — specify which Fibonacci first.** At input 3, expanding f(2) and f(1) independently can evaluate f(1) twice. Take f(0) = 0 and let f(1) toss a coin. Independent addition admits 1, whereas a rolling pair sharing that coin produces only 0 or 2. Even a deterministic addition step can expose the difference. An adjacent pair is appropriate for a proved duplicable fragment or an explicitly shared recurrence. For unrestricted source calls retain independent occurrences and supplies. Test an unused failing component too, since a strict pair can change demand.
* **P3 — require a duplication law.** The same base-case counterexample applies to two calls at one argument with an allocation-free step. Include bases, callees, captured values and the distinction between a choice already shared by the caller and a fresh choice on entry. Prove equivalence of one bound result read twice and two applications in the relevant environments, with the required support and fuel properties. A conservative syntactic criterion can discharge that law. Until then keep the refusal and suggest an explicit let when sharing is intended.

## 4. [I12](reports/REPORT-I12.md) after [#328](https://github.com/trbarbour/cleap/pull/328)

Keep the race and the independent accounting for each landed code commit. In [early_build.py](../scripts/early_build.py) ordinary work starts without the old serial wait. A completed ordinary verdict stands. On a switch the old build is stopped, outputs and store are replaced and the build command runs again. Keep the real audit comparison in the build and the stand-in confined to its isolated self-test. A later green main commit cannot settle an earlier red one.

### Where time went

The [round log, §3.10](integration/merge-log.md) has eight landings. Median readiness to merge was 14.2 minutes, meeting the 15-minute target. Seven of eight within 45 minutes falls short of 90%. The sample omits #325's conflict and includes #318 landing alone. Keep the series comparable and add an all-landings view including conflicts. A small selected sample cannot establish the long-run rate.

| Observation | Implication |
| --- | --- |
| Median 23.7 minutes before readiness, 10.6 for refresh and 0.6 after the last gate | Track opening to landing as well as readiness to landing. These medians cannot be added to recover a median journey. Faster final polling has little room. |
| #323 took 49 minutes, including 32 behind the front and 16 in refresh. #322 took 45, also with 32 waiting. | The waits overlap. They matter to each author but cannot be counted twice as queue time saved. Investigate selection and rebuild cost together. |
| #320 lost 12 minutes before refresh following a short outage | Keeping the queue alive targets a real delay. Measure automatic recoveries and time to resume. |
| Median 39 runner minutes on superseded heads, 92 unused runner minutes in total | Measure what an edit invalidated and which jobs supplied actual review evidence. Coalesce redundant intermediate pushes where possible and retain checks on the final pair. |

I checked the `early-build` events in [#323's run](https://github.com/trbarbour/cleap/actions/runs/51106149530) and [#322's run](https://github.com/trbarbour/cleap/actions/runs/51110112700). They record 522.4 + 1.5 seconds and 190.7 + 2.6 seconds respectively for the two build phases, with 187 and 55 modules built before switching and zero afterwards. The fetcher's 529.4 and 191.5 seconds waiting overlap ordinary work. Adding them as serial delay would be wrong.

The revised [estimator](../scripts/merge-log.py) is an improvement. For #323, extrapolating 522.4 × 199 / 187 and subtracting 523.9 gives about 32 seconds. The earlier 4.2 minutes depended on a slower runner. Taking the smaller estimate is cautious, yet **neither a lower bound nor an observed saving**. The last modules can dominate the dependency chain or finish together. Deleting outputs and switching stores also takes time outside the two build clocks. Record a monotonic start-to-verdict interval around the entire race. Compare it with a few matched ordinary completions on equivalent inputs and cache state. Report whether the build actually delayed the final gate.

The two live uses yield an estimated 3.3 minutes for 24 extra runner minutes. With two manual trials the log reports 3.7 for 35. Keep the ten-pair evaluation including red, late and unused cases, with manual runs and historical replays shown separately. Do not scale up on four successful predictions. The available overlap starts only when the predecessor publishes its store. Speeding up the predecessor's remaining checks can shrink the apparent saving while improving the actual queue. Judge the policy by end-to-end latency and runner cost.

### Next integration experiment

1. **Protect the last observation across retries.** In [integrate.py](../scripts/integrate.py), the final `observe` reads the PR and main before further API reads. [read_again](../scripts/main_checks.py) can now pause for 315 seconds in total for one failing read, plus request time. If main advances during a later pause, the merge request pins the head and detects a wrong first parent only after landing. Retain the single writer. Invalidate a final observation that had to back off, repeat the gates and read main again immediately before writing. Test a moved base during a delayed check. This narrows the race without making the operation atomic. On an ambiguous write failure reconcile the remote state before deciding what to do next.
2. **Replay the decision to let #324 pass #323.** P22 touched modules reaching 469 of 668 modules, so there was a plausible reason to go first. Compare oldest-ready with the actual order using estimated rebuild sets for both orders, prerequisites, store availability and the cost to #322 too. At selection, record the oldest change's remaining allowance to 45 minutes and predicted time through its own refresh after an overtake. Prefer oldest-ready when that allowance would be consumed unless a dependency requires otherwise. Log exceptions. The observed times alone cannot tell us what the other order would have cost.
3. **Reduce the work exposed to each edit.** Measure the critical import chain and rebuild set before moving the V23 writer. Keep the small typed representation and production decision independent of fixtures, census imports and reporting. Separate presentation-only changes where the import graph shows a benefit. Compare one near-root edit and one leaf edit before and after, with warm and cold stores. Avoid weakening the audit or maintaining two semantic implementations to save build time.

## Suggested order for the next briefs

First land the supply regression and fix, the duplicate-path comparison test and the named recursion refusal. In parallel, instrument queue recovery and record the selection counterfactual. Then take value-free exclusion, guarded key proofs and the closed numeral cases. Enable the narrow filter exception after the independent checks pass. Give difference constraints their own certificate brief. Keep general branching and recursive call sharing behind explicit coverage and duplication theorems respectively.
