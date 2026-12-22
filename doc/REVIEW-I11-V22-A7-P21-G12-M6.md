# CLeaP review through #315 — what the new evidence supports

Reviewed [main at 4beda440](https://github.com/trbarbour/cleap/tree/4beda44023f5f0e79d74d15717c35e1149e68987), including #307–315. #315 merged during this round. I checked the six reports, both G3 notes, selected Lean definitions, proofs and fixtures, the queue and workflow code, and GitHub job logs. I did not rebuild Lean or exercise a live early-store hit. This document recommends changes. It leaves production decisions and integration policy intact.

**The principal achievement is a better account of what counts as evidence.** V22 can distinguish constructing a function from returning one. G12 distinguishes a binding that always fails from a program with no total result. M6 can explain a successful point request using executable assignments checked independently of how they were found. The next useful step is to connect those last two results on a real query. Keep G3 in comparison mode while the lifter changes.

**Integration has improved, but the headline median answers only one question.** The latest revision waited a median 12.4 minutes. From the first time the change was ready, the median was about 26 minutes. Keep the early-build experiment and measure the cost of misses before attributing a speedup to it.

## 1. Integration after I11 and #315

### Which delay improved?

The [merge log §3.9](integration/merge-log.md) covers #308, #310, #309, #311, #312 and #313. It predates the switch enabling reuse in [#315](https://github.com/trbarbour/cleap/pull/315). Keep these clocks side by side.

| Question | This round | Interpretation |
| --- | ---: | --- |
| How long after the current revision was ready? | 12.4 min median, 5/6 within 45 min | Meets the 15-minute median goal. Misses the 90% goal. |
| How long after the first ready revision? | About 26 min median | Includes edits requested during integration and renewed checks. |
| How long before current readiness? | 34.7 min median | Includes review, builds and repairs, sometimes part of a refresh. |
| How long after the last applicable gate? | 0.8 min median | Little left to gain by polling faster. |

The distinction matters to a developer. #312 waited 17 minutes on its last revision and 32 from first readiness. #313 appears to have taken one minute, although it first became ready 44 minutes before landing. Its first integrated build exposed a G12 test expecting a refusal which A7 correctly removed. Restarting the clock for the edited revision is right for eligibility. Retain the earlier event for user-visible latency. Do not add the column medians. The intervals overlap and their middle observations are different PRs.

The longest wait, #309's 47 minutes, included planned precedence for I11 and P21. Once unblocked it took about 12 minutes. Record planned prerequisites when registering a change. The log currently calls #308 an unexplained overtake and separately records the block by #310. Keep both elapsed time and time eligible for selection. The ready queue peaked at two. The oldest-ready rule still needs a larger burst before we can judge its effect on the tail.

### What is on the critical path now?

I compared the first and last timestamps of each job's own log, using whole seconds. The audit and the three self-tests run alongside each other after build. The final column measures elapsed time from build completion through the aggregate verdict, including handoffs. It is not a sum of job durations.

| Final run | Build s | Audit s | Slowest self-test s | Build end to all green s |
| --- | ---: | ---: | ---: | ---: |
| [#308](https://github.com/trbarbour/cleap/actions/runs/51029105088) | 55 | 206 | 260 | 284 |
| [#310](https://github.com/trbarbour/cleap/actions/runs/51030784171) | 780 | 149 | 243 | 263 |
| [#309](https://github.com/trbarbour/cleap/actions/runs/51034605364) | 286 | 295 | 281 | 315 |
| [#311](https://github.com/trbarbour/cleap/actions/runs/51036964997) | 536 | 180 | 263 | 281 |
| [#312](https://github.com/trbarbour/cleap/actions/runs/51039899755) | 328 | 270 | 268 | 304 |
| [#313](https://github.com/trbarbour/cleap/actions/runs/51046694115) | 670 | 376 | 209 | 405 |
| [#315](https://github.com/trbarbour/cleap/actions/runs/51065921690) | 75 | 233 | 270 | 291 |

For these final runs the median work remaining after build was 291 seconds. A perfect early build still leaves that part of the path. Audit finished after all three self-tests on #309, #312 and #313. On #313 the difference was almost three minutes. Keep the three groups and I11's revised partition. A fourth group would not shorten either of those runs. Profile the audit's restore, sampled comparison, audit executable and coverage separately before the next split.

I accept moving AuditEqual to the audit job. [I11 §3](reports/REPORT-I11.md) includes the important negative controls for an altered comparison and an omitted build. Keep the import-only stand-in confined to the disposable self-test jobs. Add a test that the real and stand-in modules have the same imports and that no job using the stand-in can publish a store. A self-test covering the comparison itself must use the real module.

### #315 — retain the safeguards, revise the savings calculation

[The new CI path](../.github/workflows/ci.yml) uses the integration tree, and [the admission code](../scripts/store-artifact.py) checks repository, workflow, event, tree and lineage before accepting a successful [early run](../.github/workflows/shadow.yml). The front change must have landed and the waiting head must contain the predicted change. This is a sensible way to reuse compilation while retaining a check on the actual integrated tree. Keep the independent main cache. The [#315 PR build](https://github.com/trbarbour/cleap/actions/runs/51065921690) logged `found=false` and `none for this tree`. Its [main build](https://github.com/trbarbour/cleap/actions/runs/51067426688) restored a main cache. Neither is evidence of a successful live CB3 restore. I11 §5's statement that no reader uses the shadow store describes the measurement phase. §7 and [CB3](CHECKS.md) describe the current rule.

**The 13.3 minutes are estimated gross savings on historical builds.** [`shadow_saving`](../scripts/merge-log.py) deducts a minute for fetching and floors the result at zero. A missing successful end time also contributes zero. But `find_early` now polls an admissible running build for up to 600 seconds. On failure the ordinary build starts after that wait.

For #313 the refresh began around 11:10 and the predicted build failed at 11:17:32. The concurrent ordinary build reported the same failure at 11:17:43. Had the new lookup found the running prediction around 11:10 and waited for it to fail, it could have spent roughly seven minutes waiting before starting the fallback. That single case could consume about half the reported gross gain. This is a counterfactual, not an observed regression. The failed prediction gave useful early diagnostic information, but a pull request still needs its own verdict.

I would make three changes before expanding the experiment.

1. **Log signed costs.** Record lookup time, wait, transfer, unpack, jobs fetched and rebuilt, failure reason, total time to verdict and the independent main result. Keep exact prediction, usable artifact and actual restore as three separate rates. Measure time to first actionable failure as well as successful landing. Count the early and main runner minutes.
2. **Bound waiting by likely benefit.** Take a finished eligible build immediately. For a running build compare expected remaining wait plus restore time with an ordinary warm build for that change class. Start with a short measured cap and fall back promptly on failure. Keep a small ordinary-build control sample. A matched tree is evidence of eligibility, not evidence that waiting is cheaper. Do not block the front PR on its successor.
3. **Track independent verification per landed SHA.** [`backstop_red`](../scripts/integrate.py) inspects the first completed CI run in the filtered list. This implements a latest-result policy. It cannot establish that every earlier landing was independently verified. If two runs overlap, a later green result can mask an earlier failure between polls. Keep a pending set for landings which reused early work, and retain a failure until explicitly resolved or a successful rerun for that tree is recorded. Test both completion orders. This is a stronger safeguard than the current policy, not a claim that a failure was missed.

The crucial trade is when proof checks run. Restoring an already compiled module reuses the kernel and compile-time test work done when its artifact was produced. The PR's later checks still run, and independent main verification happens after merge. Do not present this as two independent pre-merge checks. Keep single-writer landing, the exact base/head recheck and the existing ban on live batching. Revisit after ten **eligible** pairs, including red, late and unused predictions. The four historical predictions justify a trial, not a reliable speed estimate.

## 2. V22 and the five decisions in the lifter note

[REPORT-V22](reports/REPORT-V22.md) closes the nested selection example. [`ZipObl`](../Cleap/Bridge/V22Zip.lean) carries the second list through recursion, tracks selection of the inner arm and distinguishes the two supplies of the head function. Its adequacy proof follows from the occurrence data. The [tests](../Cleap/Bridge/V22Tests.lean) establish the demand asymmetry of the two lists and distinguish two arrows swapped from two arrows sharing a supply. Passing separation alone would miss a swap. Counting paths inconsistent with a shared decision is conservative for a universal safety statement. Such paths must never be used as witnesses of actual answers.

The call reader found identities for all 28 returned-function users in the reported corpus. [V22Calls](../Cleap/Bridge/V22Calls.lean) evaluates an argument in the caller's invocation and a newly made function in the extended invocation. That distinction is correct. The validator still compares the uses with their call places forgotten. Its census improved by ten new fixtures, with no previous verdict changed. Neither `filter` nor `zipWith` is enabled by these proofs.

### Decisions on [NOTE-G3-LIFTER](NOTE-G3-LIFTER.md) §7

| Question | Recommendation | Acceptance condition |
| --- | --- | --- |
| Q1. Emit the arm or apply an interpreter? | Emit it. Keep the interpreter as a small independent semantics. | Derive the declaration and its record from one typed term. Prove S4 and check the independent S5 round trip before any exception. |
| Q2. What should disagreement refuse? | Refuse the G3 exception on disagreement with an otherwise valid lift. | A failed semantic proof or malformed emitted declaration must still fail the affected generation. Preserve the ordinary refusal and report both readings. |
| Q3. Include zipWith immediately? | Start with filter. | Write down the encoding of a two-arrow head and a binder carrying two fields before fixing the interface. Port zipWith separately. |
| Q4. Include call identity in the record? | Yes, as V22 P1 proposes. | Compare the call occurrence in addition to the existing site and arrow. Preserve a forwarded argument's origin. |
| Q5. When to land the near-root work? | First in a planned round, with dependent implementations starting from that landing. | Run comparison, cold build, inventory and pin checks on the integrated head. Record the dependency before other PRs become ready. |

**The strongest argument for emission is that its output can be checked independently.** Preserving existing readers is useful for migration. It is insufficient as a permanent design reason. If those readers disappeared tomorrow, I would still want a simple, inspectable declaration whose operations and sharing can be compared with the typed term. Keep the interpreter available for differential tests. Reconsider direct interpretation if the emitter grows into a second optimiser.

**Make S5 precise before implementation.** The syntax has separate contexts for results and suspended computations. A use of `read` must never be interchangeable with `run`. A delayed computation closes over the contexts at its definition. Running it twice must record two run occurrences even when both reach the same call in the same delayed body. Include the run path in the address and test a delayed call nested inside a second delay. Contrast two runs on one path, one on each exclusive branch, and two reads of a single result. Pin an unused strict binding separately from an unforced delay.

Specify what equality the reader checks. Ignore spelling and incidental metadata, preserve binding structure, run sites, supply digits, arrow order, path structure and selected fields. Keep operations explicit. [BOUNDARY-G3](BOUNDARY-G3.md) correctly observes that replacing one operation on computed values by another with the same meaning need not affect separation. A different operation table can still fail S5's stronger reproduction check. Distinguish those diagnostics. Require a separate proof or refusal for any operation capable of executing a suspended argument.

**Adopt P2.** Prove filter adequacy directly from its typed term as V22 does through `den_congr`. Retain V20's theorem as a regression during migration. Require a bridge from the new statement to the exact support obligation consumed by production. The lifter's term cannot establish its own faithfulness to the original source. Keep the independent pairing proofs and the tests that change a discarded or duplicated source call before occurrence generation.

Finally, say which executions S1–S3 describe. The pre-inlining semantics is a workable specification of allocation and sharing. A source operation and a machine invocation need not correspond one for one. If the obligation concerns logical supply separation, allow compiler optimisations that preserve observable choices and answers. If a claim includes actual evaluation counts or costs, require separate evidence. Neither definitional equality nor S5 proves a compiled execution trace.

## 3. A7 and P21 — demand and source identity

[A7](reports/REPORT-A7.md) found a real source-reading error. A catch-all branch can receive the entire number where an explicit successor pattern would bind the predecessor. Pairing caught the disagreement. Keep the [source tests](../Cleap/Bridge/A7Tests.lean) independent of the prediction, especially the cases with an undefined predecessor. The same total-number function can inspect different amounts of a partial argument. Identical right-hand sides do not justify deleting a match.

The retry in `readThrees` is reasonable because the target only chooses between justified predictions and the final comparison still checks the whole prediction. Retain a bounded progress measure as more shapes are added. The extra hole step for a three-way matcher explains its fuel requirement. Keep this operational fact out of the source graph.

**A7 P1 — investigate a derived two-step recursor before adding general course-of-values recursion.** For `half`, first try a specification by adjacent results. On total inputs start with (0,0), advance (u,v) to (v,succ u), and project the first component. This gives the desired recurrence. It does not yet justify the translation for CLeaP. The pair must be lazy enough, and computing the unused neighbour must not demand another constructor, create an observable choice or change sharing. Prove both directions in the partial semantics, testing undefined input, `succ failed`, `succ (succ failed)`, a shared unknown and the two hole depths. If the current recursor cannot express that proof, prefer a small explicitly specified two-step eliminator. Generalise only after a second example needs more history. Keep four-way nonrecursive matching a separate problem.

**A7 P2 — give the refusal a name immediately, then pair the unused unknown.** For a genuinely unused binder prove weakening for the body and existentially hide the private input. For the reverse direction supply the least admissible approximation or a concrete typed witness as the rule requires. Check the allocation footprint separately. Deleting an allocation must not silently renumber observable roots or turn two independent choices into one. A variable absent from the returned expression may occur in a guard, so check the whole body. A public but unused input remains part of the interface. A required but unused private type with no established witness should keep a precise refusal.

**P21 P1 and P2 — adopt both, with a qualification.** [REPORT-P21](reports/REPORT-P21.md) found a unique alternative for all 94 relevant failed attempts. Four of 494 recorded continuations were ambiguous in fixtures. Q24 should say a continuation carries its source match and the set of possible alternatives. One alternative split across several continuations is still identifiable. Several alternatives merged into one continuation may be ambiguous. Keep the generated coordinate and constructor path in both cases.

Show a short scrutinee such as “the match on f x” where useful. Two matches can inspect the same expression, so add a location or an ordinal within the definition when necessary. Do not use the pretty-printed expression as identity. Add [P21Tests](../Cleap/Bridge/P21Tests.lean) cases for identical scrutinees and shared macro spans. Preserve the existing no-change tests for generated statements and reason classification.

## 4. G12 — complete the existing claims before widening the language

[G12](reports/REPORT-G12.md) resolves the all-failing binding correctly. [`sread_undef`](../Cleap/Bridge/G12Read.lean) interprets that binding at bottom. If a branch demands the value it can disappear from the total answer relation, while an independent branch survives. This is stronger than either dropping every failed binding or quantifying over an empty set of numbers. Keep a proved empty relation distinct from failure to read the program. The unrecognised alias chain through `z <|> z` is a useful future test of propagation through the environment.

The shared binding description and [route agreement](../Cleap/Bridge/G12Agree.lean) are a good compromise. Keep the hypotheses about common decoding and observations visible. Agreement for the diagonal projection does not permit independently evaluating the two occurrences of a shared expression.

**P1 — implement the closed-source adapter first.** The [40-row table](../Cleap/Bridge/G12Table.lean) exposes an assembly gap in four guardless pair examples. Use `SourceLevel.joint_of_noGuard` only after checking the original registered source theorem, interface, term and query. Apply the existing assembler to that derived evidence. Leave one authoritative source registration. Where both forms are available, test that the two resulting statements agree. A mismatched input or result must refuse even when a similarly named theorem exists. Report a recognised source of unsupported shape separately from absence of a registration.

**P2 — use the requested field to eliminate a private number.** For a total pair (u,v) and a graph of the form “there exists y satisfying P(y) with result (y,y)”, the decision reduces to P(u) and u = v. For (y,f(y)) it requires checking the rest of the relation at u, including guards. The same y must serve every read. Implement this as a proved elimination followed by a check against the original graph. [M6Member](../Cleap/Bridge/M6Member.lean) provides the proposal-and-check pattern. Its current `bodyOk` evaluates a numeric sum, so the pair checker still needs to be supplied. Return a witness for a successful request and an explicit contradictory field or failed guard for an exclusion. Test both projections, conflicting repeated fields, a failed field, a remaining unconstrained unknown and a choice under which different fields determine the witness.

There is a small planning correction to P1. Four rows gain claims, but only two of those rows already have point decisions. P2 adds four point decisions, including the other two rows.

| Change applied successfully to the current representatives | Rows with all four capabilities |
| --- | ---: |
| Current table | 22/40 |
| P1 alone | 24/40 |
| P2 alone | 24/40 |
| Both | 28/40 |

This counts representatives, not language coverage. Keep the same representatives for the comparison and add adversarial variants alongside them. For example, a different result in the same coarse class may no longer determine its private variable.

## 5. M6 — checked membership and the next constraints

[REPORT-M6](reports/REPORT-M6.md) delivers the requested constructive decision for the recognised two-number fragment. At lower bound 2, the request for 5 can return (2,3). With the additional cap 4 it excludes 5. [The member checker](../Cleap/Bridge/M6Member.lean) evaluates the original guards and result on supplied numbers independently of the method that found them. Keep this separation as the solver grows. It is the most reusable design decision in the step.

Three boundaries are important.

* `answer_known` rules out unknown under totality and successful reading. The rule table still controls which exclusions the public reply can produce. A membership witness, the exactness of a particular negative search and a decision procedure for the whole fragment are different claims.
* Arbitrary coefficients **in guards along the line** now work. Coefficients in the **result defining that line** are a separate problem. A non-unit guard coefficient may yield a numeric certificate specific to the current input and request. Check it again at another value.
* The command-local increase in recursion depth and checking membership first make the four-guard example usable. They do not explain the original elaboration cost. Keep the exclusion and absence cases in performance tests, including a larger chain where membership fails.

### P1. Guarded alternatives and maximum

Proceed, beginning with a two-branch maximum. [M6Lines](../Cleap/Bridge/M6Lines.lean) proves the representation of `max a b = v` and checks covers over a supplied list using one guard list. G12 supplies branch-sensitive logical readings in its fragment. Neither supplies the missing general translation from the actual guarded choice in the source to a complete family of guarded lines. In particular, G12 still restricts a body choice following only free bindings. M6's test on the mathematical lines is valuable but does not establish the public maximum query.

Represent each alternative by its line, local guards and decision path. Keep common guards separate. Prove that every source answer is represented by some compatible branch and that every accepted assignment reconstructs an answer of that branch. Require a cover for every reachable branch to exclude, and one checked member to include. Preserve the useful behaviour of `decideLines` which can still find a member after an unreadable line, while that unreadable line prevents a global exclusion. Overlap at (v,v) is harmless for membership. It gives no permission to deduplicate runs.

Test a deliberate guard swap and a missing branch. Also share a single choice between two result occurrences. A checker that silently takes a different branch for each occurrence can invent a mixed pair. This is the point at which G12's identity information is essential.

### P2. “Any” with coupled guards

I disagree with the premise that an existential request needs the least result. It needs **one checked witness**. A least-result policy adds an optimisation theorem. A complete negative answer additionally needs evidence that all assignments fail. Keep these contracts separate.

Start with the [capped sum](../Cleap/Bridge/M6Client.lean). With a,b ≥ lo and a+b ≤ h, try (lo,lo). If 2·lo ≤ h it succeeds. Otherwise the lower bounds and cap contradict one another. This gives a complete constructive decision for that shape. Next use an asymmetric lower bound and a coupled inequality where the independent endpoints fail but another assignment works. For instance a ≥ 3, b ≥ 1 and a ≤ b admit (3,3). Reject a solver that declares absence after trying (3,1). For unsupported coupled systems allow a checked candidate to succeed and otherwise retain unknown. Iterating point decisions over unbounded values cannot establish global absence.

### P3. Repeated unknowns and coefficients

Do `a + a` first. Once a public offset is removed with an explicit image check, an odd residual has no preimage. An even residual fixes a to half that number. Recheck the guards and original expression. If a second independent variable is absent from the result, it remains available to the guards. The one-variable double has a singleton or empty preimage. A two-variable line would overstate the freedom in the former case.

For a subsequent fixed positive weighted sum, a divisibility test alone is insufficient over naturals. For example 2a + 3b = 1 has no natural solution despite the coefficients having greatest common divisor one. Require a reconstruction map and a nonempty integer parameter interval after imposing nonnegativity. Treat a zero coefficient separately. Preserve the two-piece bound only when the substituted guards really have the interval property. Keep a rejected non-linear control and the existing arithmetic axiom checks.

## 6. Suggested order

1. Keep CB3 on probation. Measure actual hits and signed misses, and account for every independent main verification. Preserve both readiness clocks.
2. Land the guardless source adapter and the determined-field decision. Check the six newly complete G12 representatives. Add the one-variable double and the coupled cap to M6.
3. Start the next near-root round with the filter occurrence representation and call identity in comparison mode. Update Q24 and distinguish repeated matches when that metadata is available.
4. Follow with the guarded maximum as one end-to-end client. Require a generated graph, membership, exclusion and a negative test for inconsistent shared choices. Study the two-step recursion separately from matcher recognition.

The architectural test is whether proof, explanation and execution refer to the same program and the same observations. A wider reader, a larger table and a shorter queue are useful only insofar as those connections remain checkable.
