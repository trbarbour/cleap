# CLeaP after #292 — design review and integration timing

Reviewed [main at fd0b9ff5](https://github.com/trbarbour/cleap/tree/fd0b9ff523fba0652b07187aeb72d4ea63f1065e), PRs #293–305. I checked the seven reports against selected Lean definitions, proofs, tests and generators, the integration scripts and the final Actions logs. I replayed queue orders and self-test timings from those records. I did not rebuild Lean or run an alternative CI configuration. The recommendations below leave the current merge procedure and language rules in force.

**My assessment.** A6 has the right architecture for changing a program's representation while preserving its meaning. G11 now serves a small but decisive example of sharing. M5 can use essentially the same calculation to produce positive and negative answers for a useful fragment. V21 has established why the earlier criterion for relaxing G3 was insufficient. Keep the production refusal while strengthening the connection between the checked data and the generated program.

**Integration needs two changes together.** Limit how often a ready change can be passed over, and shorten the mandatory work on each integrated tree. Optimising the final merge command or buying a larger shared cache would address little of the observed delay.

## 1. Where the time went

### Use the corrected readiness times

[Merge log §§3.7–3.8](integration/merge-log.md) gives two readings of the latest round. Use the corrected table at the bottom of §3.8. The automatic calculation counted some changes as ready before their I10 conversions were tested and reviewed. It also treated #300 as approved only after most of its integration was over. The errors go in opposite directions.

| Elapsed time | Previous round | I10 round |
| --- | ---: | ---: |
| Median readiness to merge | 9.5 min | 23 min corrected |
| Landed within 45 minutes | 10/12 | 8/10 corrected |
| Longest wait | 71 min | 105 min corrected |
| Median last applicable gate to merge | 0.7 min per I10 §4 | 0.7 min |

Both N3 targets were missed. Counting only the eight refreshed code PRs, the corrected median was **31.5 minutes**. The two one-minute landings dilute that measure. Separately, the median **opening to merge** for the nine code PRs including #295 was **102 minutes** from GitHub timestamps. That clock includes preparing a reviewable revision, CI, repairs and review. For example, #303 opened at 05:05:55 UTC and landed at 07:17:06, but was ready at 07:07. Queue improvements alone cannot recover its first two hours.

Record a readiness event with the exact head, reviewed ancestor, review receipt, required runs and reason review carries over. When adapting a branch by hand, establish readiness anew. Preserve the original event across a verified clean or regenerated refresh. Report time before readiness separately from service after selection, and label any reconstructed fallback. Use the same recorded events in [integrate.py](../scripts/integrate.py) and [merge-log.py](../scripts/merge-log.py). The current log's “waiting for main's run” can include time spent while that run happened to overlap preparation. Record whether the integrator actually waited for it.

### Replaying the rush

Between 04:43 and 06:39 the integrator delivered seven code PRs in 116 minutes. #299 was ready at 04:45 and landed at 06:30. #304, ready at 05:44, landed before it. A dependency may justify a particular inversion, but the cost should be visible. The final gates were followed by merges in under a minute for both PRs.

Here are the job durations in seconds from first to last log timestamp, using whole-second timestamps. “Built” counts Lake lines marked Built, excluding fetched outputs. A and B run concurrently after build. Links lead to the measured runs.

| PR | Ready UTC | Merged UTC | Built | Build s | Self-test A s | Self-test B s |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| [#297](https://github.com/trbarbour/cleap/actions/runs/50974972006) | 04:43 | 04:54 | 0 | 57 | 261 | 305 |
| [#296](https://github.com/trbarbour/cleap/actions/runs/50976367756) | 04:50 | 05:10 | 160 | 494 | 164 | 293 |
| [#298](https://github.com/trbarbour/cleap/actions/runs/50978797816) | 04:53 | 05:33 | 202 | 706 | 280 | 445 |
| [#300](https://github.com/trbarbour/cleap/actions/runs/50982216293) | 05:18 | 05:55 | 276 | 700 | 224 | 438 |
| [#304](https://github.com/trbarbour/cleap/actions/runs/50985421177) | 05:44 | 06:10 | 122 | 465 | 223 | 355 |
| [#299](https://github.com/trbarbour/cleap/actions/runs/50987839342) | 04:45 | 06:30 | 177 | 622 | 209 | 470 |
| [#302](https://github.com/trbarbour/cleap/actions/runs/50991024600) | 05:44 | 06:39 | 18 | 178 | 214 | 233 |
| [#303](https://github.com/trbarbour/cleap/actions/runs/50997038140) | 07:07 | 07:17 | 0 | 67 | 347 | 391 |

**Ordering affects fairness, but cannot supply all the missing capacity.** I took the corrected minute timestamps and assigned each of the seven changes its observed time from the later of readiness and previous landing to its own landing. In table order these are 11, 16, 23, 22, 15, 20 and 9 minutes. For each of the 5,040 orders I started each change at the later of its readiness and the preceding finish, adding that change's fixed service time. This deliberately ignores dependencies and assumes that changing the base never changes rebuild cost. It is a diagnostic model, not a prediction of a particular merge.

* The smallest possible worst wait in that model is **60 minutes**. One order achieving it is #297, #296, #299, #298, #300, #302, #304. The first four arrivals alone need 70 minutes of work. All four would have to finish within 55 minutes of 04:43 to meet their individual 45-minute deadlines.
* Optimising only the count under 45 minutes can give nine of ten on time while leaving #298 waiting 106 minutes. The apparently better score merely moves the outlier.
* Adopt oldest-ready-first among eligible changes, with one documented overtake for a dependency that unblocks other work. After that, take the older change next unless it is actually blocked. Log the blocking PR and when the block clears. Report maximum wait and number of overtakes alongside N3. Do not reset age after a mechanical refresh.

### The next two CI experiments

**First, use the timings already emitted by [test-checks.sh](../scripts/test-checks.sh).** B was last among the parallel Lean checks on all eight runs. #302 already moved 063 to A. #303 still spent 391 seconds in B after a 67-second build that compiled zero jobs. A rerun of the same build with perfect cache hits would still have waited for B.

Try three concurrent groups with the same exhaustive discovery and failure checks. One reproducible partition by the numeric prefix in `scripts/checks.d` follows. This is a test schedule, not a new list of which tests exist.

| Group | Prefixes | #303 sum of per-file seconds |
| --- | --- | ---: |
| 1 | 050, 064, 080, 040, 065 | 227 |
| 2 | 070, 060, 062, 141, 100, 140, 010, 110, 005, 015, 090 | 226 |
| 3 | 120, 063, 130, 020, 061 | 227 |

I assigned the longest files in #303 first to the lightest group, then replayed that fixed assignment on all eight logs. For each run I compared the longer existing file sum with the longest of the three new sums. The total difference was 1,154 seconds, about 19 minutes over eight runs. Moving 063 as #302 already did accounts for roughly five of those minutes when replayed across the older runs. **About 14 minutes across eight runs** is the more relevant incremental estimate. It excludes startup, extra downloads, runner variability and competition from other jobs. #303 supplied the weights, so validate on fresh changes. Fail on an unassigned, repeated or empty group and compare the complete test manifest and outcomes. Retain the change only if measured elapsed savings justify the runner cost.

**Second, measure the tail of the build itself.** In the six runs that compiled anything, [AuditEqual](../Cleap/Bridge/AuditEqual.lean) finished last among the logged built jobs and took 65–116 seconds. It imports AuditAll and samples two reference walks. This is separate from the full CM1 comparison that I10 already sped up. The [Lake configuration](../lakefile.toml) includes it through the bridge glob. First measure how much of its time overlaps other tasks. Then try running the two sampled comparisons as parallel leaves after AuditAll, retaining both root orders, samples, heartbeat budgets, audit membership and the aggregate gate. Check cold and warm builds and the inventory. Do not count the entire job duration as savings. If the import or audit cost is duplicated, the split may lose.

If the queue still misses N3, test **one change ahead in shadow mode** before changing the single-integrator rule. While A runs on base M, construct a disposable candidate for B on the predicted result of M+A. Check A and A+B separately. Measure how often A lands exactly as predicted and how often the work is wasted. This differs from batching because A can land alone and a red B cannot delay A. Until policy and tooling establish safe reuse, run the ordinary check on the actual base. Tree equality by itself says nothing about review inheritance, path-triggered checks or a workflow's event context. Discard on a moved head, changed base, different trigger set or failed predecessor. This would require a separately approved trial.

### Decisions on [I10](reports/REPORT-I10.md)

* Keep the store key and the six-machine memo comparison. The full gate fell from about 53 minutes to 13–14 in the reported trials. Preserve a check that the partitions cover exactly the reference roots and each shared walk still sees the complete input in both orders.
* Accept the recommendation to defer moving the two check-only memos. The local edit cut rebuilds from 402 to 131, but only one of 43 historical landings would have benefited. Revisit on the next real change confined to those memos.
* Keep per-contribution files and #302's inventory bootstrap fix. No observed refresh conflicted. The live round did not exercise the generated-conflict exception, so keep the negative regeneration tests and the review requirement whenever anything else changes.
* Keep batching parked. None of 32 logged pairs qualified. For the two refused solely through generated lists, replay dependency analysis on the underlying contributions, regenerate the aggregates and check the union before estimating any benefit. The union still imports the entire tree. Ignoring a shared generated path cannot establish independence. Keep the default exclusion of audit policy, including Audit/Library.lean.
* Across the round, the table reports a median 45 runner-minutes on superseded heads versus 18 on landing heads. These are resource totals, not wall time or necessarily waste. Separate abandoned runs from successful checks required for initial review. Cancel redundant work on superseded revisions only when no gate or review receipt still depends on it.

## 2. V21 — the right theorem, and what remains trusted

[REPORT-V21](reports/REPORT-V21.md) settles the distinction raised in #292. [V21Twin](../Cleap/Bridge/V21Twin.lean) shows that two independent calls at one supply and a single result read twice can satisfy the same equations and V20 invariant. The well-behaved occurrence data can even erase to the wrong program by definitional equality. This is a concrete counterexample to using erasure as authentication of the occurrence data.

[V21Occ](../Cleap/Bridge/V21Occ.lean) now proves two things with different jobs. `OnePer` gives pathwise uniqueness of an occurrence at a supply. `DCall.disjoint` uses it to separate independent calls throughout the recursion. V20's invariant supplies the dependence argument. Retain both and record the distinction in Q25. A shared value can be read twice. A shared closure can be invoked twice. Counting syntactic occurrences of the closure's body alone cannot distinguish those executions.

**P2 — keep production unchanged for now.** I agree that a future exception must use `G3Obl` for the current reading. I would add one more requirement. State where the occurrence semantics becomes authoritative. Today the theorem quantifies over supplied data. [V21Read](../Cleap/Bridge/V21Read.lean) and [V21Exact](../Cleap/Bridge/V21Exact.lean) are trusted to associate that data with the actual unit, including its other arms, matcher and fuel level. [The comparison](../Cleap/Bridge/V20G3Class.lean) re-reads the body and checks the evidence. That is a useful defence against stale data. Repeating the same reader cannot detect a systematic omission by that reader.

I would first produce a typed, occurrence-preserving representation at lift time, before substitution or reduction can erase a discarded computation. Give it an explicit interpretation for binding a result, invoking a delayed computation, selecting a continuation and assigning a supply. Prove the invariant on this representation and generate the relevant unit from it. Keep the independent reader as a cross-check. The remaining trust in emission and association with the original definition must be documented even then. A second proof of equality after erasure cannot close that gap. This need only cover the small filter class initially.

Before switching, require a single production decision procedure with a typed refusal and evidence for the exact unit. Discharge **only** G3, rerun or preserve every other check, and fail closed on a read limit, unexpected instance, unsupported operation or mismatch. Test a body failing both G3 and another check. A successful exception must leave the other refusal observable. Retain the discarded argument, hidden digit, repeated matcher, repeated fuel call and wrong-theorem tests. Include a change to the operation table with the same occurrence skeleton. The current `dataIsReading` compares the body. Document which operation properties are irrelevant to separation and check any that become relevant before widening contexts.

**P3 — do this before composing returned summaries.** The six forwarded bodies now validate. The remaining four missing records in the V21 snapshot comprise three unknown receivers and one analysis limit. [V21Arrows](../Cleap/Bridge/V21Arrows.lean) handles one use. A callee name cannot identify the value returned at two call sites. Use the owning unit and structural call occurrence for the static identity, and the invocation environment for its dynamic instantiation. Preserve the source argument's identity through forwarding. Two different calls can return the same argument, and a single call can produce a result used multiple times. Test both cases plus two calls returning different closures and a partially applied function with a captured prefix. Giving every return a fresh independent choice would break sharing.

**P1 — proceed with zipWith in comparison mode.** [ListCase](../Cleap/Bridge/V21ListCase.lean) establishes selection and the fields handed to the continuation. It does not establish the whole nested recursion. Combine the outer list arm, the selected inner arm and both supplies of the head operation in one path judgement. Test an empty first list with a failing second list against the actual source demand, an empty second list with a failing head operation, a shared choice in both lists, and a mutant swapping the two arrow supplies while keeping the right tail. Preserve the distinction between alternative paths and two calls on one path.

## 3. A6 — preserve the original meaning when matching changes shape

[REPORT-A6](reports/REPORT-A6.md) implements the design I hoped for. [`refineAll_iff`](../Cleap/Source/CaseRefine.lean) proves whole-term equivalence. [A6Refine](../Cleap/Bridge/A6Refine.lean) carries soundness and coverage back to the original term. The `Known` set prevents a second match from reinterpreting the first refined binder. This explains why two representations may have the same meaning yet only one matches the generated program. Keep the independent source term as the public specification.

**P1 — extend the matcher table, with a demand test before each new shape.** Separate a nested decision on the predecessor from a decision that ignores it. The former can compile into zero, one and two-or-more alternatives. The latter must work on a successor whose predecessor is undefined when the result does not inspect it. A rewrite that always inspects a second constructor would pass all total numeral examples and fail this one. Test the same partial predecessor with a branch that actually needs it, plus shadowing and a repeated match on the outer variable. Require evidence for the field supplied to each continuation and equivalence on the original term. Reuse V21's selection ideas where applicable, without making source meaning depend on the production validator.

[The tests](../Cleap/Bridge/A6Tests.lean) establish the zero-or-input result for `privR`. Distinguish this proved graph from automatic emission of a readable `graph_iff` for arbitrary number cases. The latter and the pair routes remain separate work. The positional mismatch trace is a good model for P20. It preserves both a binder and the occurrence that used it.

The listing optimisation also sets a good precedent. `firstFalse_agree` describes just the entries consulted up to the first failure. `listAtX_eq` preserves the individual answers. Keep independent certificate replay, especially if M5 starts sharing more work between requests.

## 4. G11 — the empty interface and nested choice

[REPORT-G11](reports/REPORT-G11.md) makes the [closed diagonal example](../Cleap/Bridge/G11Closed.lean) an effective language test. The guardless theorem is general and a guarded body is an instance. This avoids introducing an artificial demand. The [tree examples](../Cleap/Bridge/G11Tree.lean) separate the roots reserved for a choice from those demanded by a valuation. Retain both facts. Reassociation preserves the readable answer relation in the example. It need not preserve order, multiplicity, fuel or the identity of decisions.

**Should the number and joint routes share the choice entry?** Keep their existing proof producers for now. Share a description of a recognised binding before reduction, with binder origin, choice tree, reserved roots and the selected-path agreement law. Let each producer prove that its own reading realises that description. Test their common fragment by projecting both graphs to the same total observation and proving equivalence. This lets the number route reduce calls and recursion without making the joint route recover an erased `choice2`.

The case to prioritise is an all-failing binding. If the body ignores it, there can still be an answer. If a demanded field reads it, there is no total result. A blanket existential over successful natural alternatives would get the first case wrong. Keep the current refusal of an unsupported readable theorem. For an extension, allow a partial witness with an explicit observation relation, or prove irrelevance and omit the binding. Test a demand that depends on an earlier choice, so that dropping the binding globally is also wrong. Preserve the existing distinction between an absent readable theorem and proved emptiness.

One report boundary moved during integration. G11 §7 C1 describes the public two-unknown refusal at that step. M5 subsequently serves the public all-free numeric sum via [GraphGen](../Cleap/Bridge/GraphGen.lean). Closed and choice graphs still use the value form. Document the supported combinations in a small executable table, including whether each generates pairing, a readable graph, assembled claims and point decisions. These capabilities need not coincide.

## 5. M5 — turn the exclusion calculation into a decision

[REPORT-M5](reports/REPORT-M5.md) is the strongest next opportunity for users. At lower bound 2, [the client](../Cleap/Bridge/M5Client.lean) can certify exclusion of 3, generate 4 for an existential request and prove membership of 5 with a supplied pair. The [tests](../Cleap/Bridge/M5Tests.lean) still supply (2,3) for 5. The two-piece proof for a million is symbolic. It does not measure the cost of constructing and running a unary million-element value.

**P1 — highest priority.** In [M5Fibre](../Cleap/Bridge/M5Fibre.lean), `cover?_iff` has explicit premises. The request is total, the reader returns a line, and every leading guard is in scope on that line. Under them, failure to find a cover rules out non-membership. Constructively that gives double negation of membership by itself. Moreover, an existential proof in `Prop` is no executable pair. There is no reason to introduce a classical principle here.

Factor the computation in `coverAt?` into a decision returning data with three cases.

1. A globally false guard or incompatible endpoints gives covering pieces. Preserve the separate empty-image case.
2. Otherwise take the larger of the line's lower endpoint and the tightest applicable lower bound. Show it is at most the line's upper endpoint and every upper bound. An equality contributes both bounds. Evaluate the reconstruction map at that parameter, check nonnegativity before converting integers to naturals, and return the assignments. Prove that they satisfy the leading guards and produce the requested result. Use `fibre?_reconstructs` to justify the calculation, keeping the actual assignments in data.
3. Return unsupported when the hypotheses cannot be established and no sound independent exclusion succeeded. In particular, a guard with an unsupported slope cannot simply be ignored when proposing a positive result.

This decision concerns one requested value. It can work even when the global witness law cannot separate two binders. For example, add a coupled guard `a + b ≤ h` to a request for `a + b = v`. Along the fibre it becomes the constant test `v ≤ h`. This is a useful next acceptance test. At lower bound 2, ask for 5 with h equal to 5 and then 4. Also test equality at a single feasible point and a guard with slope 2 that must not inherit the current completeness claim.

**P2 — change the wording now.** Prefer “generated from the lower endpoints of the private intervals” for the independent two-variable law. For a point request show “5 with a = 2, b = 3”. Select wording by the evidence that generated the witness. Counting binders alone would mislabel a later coupled solution. Update the message pins deliberately.

**P3 — accept finite unions after the single-line decision.** For `max a b = v`, both segments are needed and their intersection at (v,v) is harmless for membership. Check coverage of every segment to exclude and require only one reconstructed assignment to include. Recompute segments from the term, rejecting an omitted branch. For a choice, retain its path, guards and shared decision identity. Independently unioning the alternatives of two reads would reintroduce G11's mixed pairs. An empty list must mean proved empty, with unsupported reading represented separately. The representation theorem for maximum does not by itself add a maximum reader to the source language.

**P4 — profile before raising any limit.** The observed failure is elaboration recursion depth on a four-guard value request. It does not establish a runtime search bottleneck. Compare the same body with two, three and four guards, `freeN` alone, `fibreCover` alone and both root orders. Measure proposal, replay, status reduction and message rendering separately, for both a member and an exclusion. Compare evaluated data with kernel reduction of the corresponding proof. If repeated absence work dominates, share it within a listing only under an agreement theorem like A6's. If proof reduction dominates, isolate the arithmetic lemma and keep large data out of definitional equality. Preserve table order, hint priority and exactness diagnostics. Two tables are a useful reproducer, a poor permanent client interface.

## 6. P20 and E14 — diagnostics and ownership

**[P20](reports/REPORT-P20.md) P1 — update Q24 with two levels of identity.** The coordinate identifies a binder in the lifted statement. The source declaration and subexpression position identify its origin in that revision. Spelling is presentation. A generated role, ambiguous origin and missing origin are distinct outcomes. A position is not a persistent identifier across edits. Keep [the erasure and ambiguity tests](../Cleap/Bridge/P20Tests.lean) when the lifter changes.

**P2 — name the continuation's alternative.** This accounts for 71 of 89 cases in the report, whereas the interior-local pilot has only a fixture. Prioritise the former. Record the source match position and the pattern path, allowing one generated alternative to correspond to several nested decisions as in A6. When correspondence is ambiguous, show the enclosing match and the lifted coordinate. Keep the pilot narrow until a real client needs it. Require alpha-renaming to change only the displayed name.

**[E14](reports/REPORT-E14.md) — keep the current provider guard and exact exceptions.** [Coverage](../Audit/Coverage.lean) now checks both the exact test modules and the names intentionally derived twice. This preserves the independent B7 experiment. The old numeral spelling has been removed. The [consumer check](../Cleap/Meta/Provider.lean) improves feedback for the commands it covers. Other elaboration paths still depend on the audit.

I would not move the policy into [Atomic](../Cleap/Meta/Atomic.lean) solely because another change happens to touch it. A generic transaction should know how to run a validation hook and roll back, without importing bridge policy. First show which command paths actually pass through it. A hook there cannot cover a path outside the wrapper or a use that creates no declaration. If a real gap appears, validate the newly generated declarations before commit, test rollback and retry with the same names, and retain the independent whole-environment audit. Do not block imports needed to explain a conflict.

## 7. Recommended next round

1. Fix readiness accounting, record overtakes and measure the three-group self-test trial. Keep serial landing and all existing gates.
2. Produce an executable positive or negative answer for M5's in-scope point requests and isolate the four-guard depth failure.
3. Establish call-specific returned identities and exercise V21 on nested selection. Document the trusted reader boundary before changing production.
4. Extend A6 and P20 together around the predecessor example. Require correct demand and a useful explanation for the same source program.
5. Use G11's conditional demand test before generalising M5 to choices. Keep the provider hook and wider provenance pilot contingent on actual clients.

The success criterion for the language is a user-visible answer or a precise account of why the system cannot decide, with the proof tied to the program the user wrote. For integration, count how long that change waited from its first valid readiness event, including the slowest change in a burst.
