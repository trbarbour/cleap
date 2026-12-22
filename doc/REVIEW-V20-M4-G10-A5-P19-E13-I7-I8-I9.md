# CLeaP after #276 — what the new proofs justify

Reviewed [main at f241cb15](https://github.com/trbarbour/cleap/tree/f241cb15e67fc6e7d3714b7f3393150349026551), including the corrected #275, #277–289 and #291. #289 landed last and incorporates the protection changes relevant to #290, which closed unmerged. I read the reports, selected Lean definitions, proofs, generators and tests, integration code and Actions logs. I did not run a separate Lean build. This review recommends changes without altering policy or production behaviour.

**My priorities are to keep the source semantics independent while fixing case refinement, serve the closed shared-choice example, and give V20 a precise interface for consuming its proofs.** M4 is ready to move beyond unique preimages. On integration I would spend less effort on batching than I proposed in #276. The new measurements change the expected payoff.

## 1. What V20 proves about a refusal

[REPORT-V20](reports/REPORT-V20.md) and [#275](https://github.com/trbarbour/cleap/pull/275) close the immediate issues in the last review. [V18Lams](../Cleap/Bridge/V18Lams.lean) generates the summary for `apply2` upstream of the aggregate. [PairTarget](../Cleap/Meta/PairTarget.lean) renumbers receiver references through choices and checks unresolved supply arguments in the choice spine. Return-chain exhaustion now has a distinct cause. V20's census of 582 validated, 6 failed and 9 without records is a snapshot on that branch. The increase over the corrected V19 baseline comes from fixtures. Six forwarding cases and the two unknown list receivers still lack records. The ninth is the depth-limit test.

The important gain is [`filter_H3`](../Cleap/Bridge/V20Filter.lean). It combines equations for the real lift and its Boolean matcher with two digit inequalities obtained from validation and record shape. The recursive sites must each differ from the predicate site. Uniqueness is per depth on comparable paths. The predicate remains opaque. This is a useful division of labour. The record need only establish the facts that the semantic theorem actually consumes. I would expose the small premises of `filterClass_inv` as the stable interface and keep the validator as one producer of evidence.

### A distinction that matters before relaxing G3

`FAdequate` says that changing the predicate while preserving its answers at the listed arguments preserves the result. This is a **dependence theorem**. The empty-relation counterexample in [V20Adequacy](../Cleap/Bridge/V20Adequacy.lean) is a valuable test. There is a further distinction between dependence, occurrence and multiplicity. Two calls with identical arguments can be indistinguishable from one call in a pure result. Two identical entries in a relation in `Prop` are also indistinguishable. Even the equation `let _ := p s h; r` can reduce to `r` without recording a use.

This does not invalidate H3. It determines what can consume it. If G3 protects extensional support, state and prove the implication from `G3Inv` to that precise production obligation, documenting why coincident uses are harmless there. If the obligation counts dynamic uses, introduce occurrence or trace evidence and prove that erasing it gives the current equations. A good discriminator is a copied closure that uses exactly the same argument twice on one path, paired with a control that uses it once on each exclusive branch. A mutant with different arguments alone will miss this distinction. Keep production G3 until the consumer is explicit.

### Recommendations on P1–P4

1. **Generate matcher evidence, one new eliminator at a time.** The correction that `filter.M1` matches a Boolean matters. Take a list matcher next, testing empty and cons branches, narrowing, failure, guard, cut and choice. Show that the continuation receives the correct fields as well as proving selection uniqueness. For `zipWith`, compose evidence for the actual nested selection before treating the whole recursion as covered.
2. **Read the contexts from the equations.** In [V20G3Class](../Cleap/Bridge/V20G3Class.lean) the short list of candidates is a discovery mechanism. Replace it with reconstruction under binders, checking scope and the generated equations in the kernel. Preserve the restrictions on free variables. A context of type `α → LL α → LL α` alone places no linearity requirement on its second argument. Test a context that duplicates the result and one that discards it. Decide which the theorem permits separately from which the recogniser accepts.
3. **Defer arbitrary earlier-supply capture.** [V20Arrows](../Cleap/Bridge/V20Arrows.lean) proves the index shift through partial application and forwarding for closed summaries. It has yet to make `forward.L` a recorded return. First connect that case end to end. Then represent each captured use by its originating arrow and a relative path. Partial application freezes the supplied prefix. Returning a closure does not allocate it afresh. Test two calls of one residual closure versus two independently created closures, with a collision in the captured prefix only. Preserve the refusal for genuinely unknown elements.
4. **Add an evidence column to the comparison, keeping the raw pins independent.** Move the combined display downstream of the H3 providers. Retain historical validator and production outcomes even when an exception is justified. Today `compareLine` checks a generated-proof name derived from the prefix and matches any production refusal. Before making this authoritative, check that the refusal is G3 and the theorem has the expected type for this exact lift and sites. Test an unrelated registered theorem and a second refusal reason. Neither should suppress a discrepancy.

The `Repr` round trip is acceptable for proposing data here. The equations and digit checks still have to prove the actual conclusion. That does not certify that the printed record round-trips faithfully. Use explicit quotation or an equality check if a later theorem depends on that identity.

## 2. A5 — keep the source independent of pairing

[REPORT-A5](reports/REPORT-A5.md) retires the older checker family, generates a rule inventory and makes the gaps in exactness visible at the particular input. The two-row result is now usable for `freeN` when the peeled bodies satisfy the bound and the proposer supplies the proof. This distinction is worth retaining in the public explanation. An exact search of a restricted table can establish that none of its rules applies. Deleting a root cannot establish a negative answer to the original query. [A5Tests](../Cleap/Bridge/A5Tests.lean) exercises both a removed root and a bad hint.

**P1 — accept refinement, with a separate source-to-source pass.** [`refineCase_iff`](../Cleap/Source/CaseRefine.lean) proves equivalence at every environment and result, including partial results. Use that unusually strong result. Keep a faithful source term for specification and diagnostics. Derive a refined term for pairing and transport the pairing theorem back to the original. If `source%` performs both operations, expose the original and the equivalence. Changing only what `source%` emits would make two readers agree by construction and lose an independent way of detecting mistakes.

The local theorem is the start. Prove congruence under every enclosing construct traversed and a whole-term equivalence. Recurse over the original syntax so newly introduced bindings cannot trigger repeated refinement. Preserve a source map through weakening. Test nested cases, shadowing, a partial successor, both private-result examples and the public control. At a positive input `n`, `privR` must still admit zero as well as `n`. Check the original graph, paired target and a client proof together. Keep the typed limit wherever transport or pairing still fails.

* **P2 — fix trace lookup first.** Match the structural path and binder occurrence, using location for presentation. Two generated subterms can share a span. Return an enclosing location explicitly marked as approximate if no unique match exists. Coordinate this with P19.
* **P3 — share within a listing after proving agreement.** The current `proposeS_eq` and `findAtXS_eq` preserve the actual proposal. Extend that property across requests using the same chain, binder interpretation and agreement on the environment entries read. Test a change to an irrelevant entry, then to the first failing atom. Keep replay independent. A summary valid for the outer chain cannot be transported blindly beneath a binder.
* **P4 — retire the orphaned search helpers** after checking downstream users. Preserve useful behavioural examples as tests of the extended library. Reintroduce an adapter only for a client that needs its contract.

## 3. M4 — from one inverse to all possible witnesses

[REPORT-M4](reports/REPORT-M4.md), [M4Client](../Cleap/Bridge/M4Client.lean) and [M4Tests](../Cleap/Bridge/M4Tests.lean) demonstrate that a public offset can participate in the graph, witness, exclusion and explanation. This took coordinated reader changes. Keep the image condition `lo ≤ v` even where X8 proves it redundant. It explains when subtraction recovers a preimage. For an independent offset `k` and lower bound zero, `v < k` would otherwise be able to masquerade as the preimage zero.

**P1 — yes.** Attach source references to the atom's operands and print both the source inequality and the evaluated values. Keep the checked normal form accessible. Render a source inequality only when its reconstruction is justified, especially when converting integer coefficients back to natural subtraction. Use P19's provenance rather than matching names.

**P2 — adopt a relation for the preimage, with an executable representation per fragment.** A single interval of assignments is too restrictive. An interval of *parameters* and a reconstruction map serves both proposed examples.

| Result at requested value v | Parameters and reconstruction |
| --- | --- |
| `max y k`, v below k | Empty |
| `max y k`, v equal to k | t from 0 through k, y = t |
| `max y k`, v above k | Singleton y = v |
| `y₁ + y₂` | t from 0 through v, (y₁, y₂) = (t, v − t) |

The last row is correlated. Independent intervals for the two variables lose the equation. Require a proof that every true preimage is represented for exclusion, and that each proposed member reconstructs a true preimage for positive evidence. An overapproximation can suffice for exclusion if every represented assignment fails. It cannot justify returning an arbitrary represented witness. Keep “unreadable”, “empty image at this value” and “all preimages fail the guards” separate.

The decisive test is `y₁ + y₂ = 3` with both unknowns at least 2. At t = 0,1 the first lower bound fails. At t = 2,3 the second fails. No single guard excludes the whole fibre. Check a finite cover by pieces with a failing guard per piece, reject a certificate missing one point, then change 3 to 4 and recover (2,2). Prove the interval cover arithmetically so the certificate need not grow with v. Start with addition. M4's recursive maximum stops at source recognition and its choice encoding lacks a graph. A richer inverse reader alone fixes neither.

**P3 — finish the interface.** [GraphGen](../Cleap/Bridge/GraphGen.lean) already folds several recognised lower bounds with `max`. Pin a public theorem with two crossing lower bounds, equality, an upper bound below both, and no lower bound. Expose the theorem through the selection record with the endpoint membership proof. Keep the computational endpoint available independently of erasure. Preserve M4's axiom checks when changing the arithmetic tactic or the shape of the goal.

The readers need different evidence, so I would share a small description of recognised addition and its dependencies first. Prove agreement on the intersection of their domains. A common recogniser that accepts only what all four can handle would unnecessarily shrink the graph language.

## 4. G10 — the strongest test is now the simplest program

[REPORT-G10](reports/REPORT-G10.md) delivers the shared binary choice for a guarded public pair. [G10Choice](../Cleap/Bridge/G10Choice.lean) excludes both mixed pairs and admits them for independent choices. The mutant giving a second read a fresh root is particularly valuable. The generated membership or exclusion theorem from `#logic_graph_decide` decides a point of the readable graph. It makes no claim about how soon execution finds it.

1. **P2 first.** Support an empty public telescope and the empty conjunction. A trivial guard must incur no evaluation, fresh identity or extra demand on a partial term. Generate the graph of the closed shared `(z,z)`, prove the same diagonal law and run the independent control. Then add an unconstrained private natural. Its graph can remain meaningful even when finite point decision is unavailable.
2. **P1 next.** Preserve the nested binary tree and one root per decision. Distinguish a statically reserved footprint from the choices actually demanded along one path. Prove freshness, agreement off the footprint and reuse of the selected value for all reads. Test both associations of three alternatives, duplicate alternatives, an unused failing alternative and a nested choice depending on an earlier witness. Equal answer sets under reassociation do not license changing sharing, order or fuel behaviour.
3. **P3 now.** Say “private bindings” and list free, deterministic and choice bindings separately. Count actual choice roots independently. Avoid counting deterministic bindings as search dimensions.

Keep the optional shape readers and panic-abort jobs. CG1 is a useful line-based check with exemptions. It cannot catch every extraction moved across a newline or hidden in a helper. Test the shape readers directly on unsupported expressions and retain a cold run when changing reduction around `choice2`.

## 5. P19 and E13 — identity and attribution

### [P19](reports/REPORT-P19.md)

**P1 — update Q24.** The five connections have typed reasons and common [attempt handling](../Cleap/Meta/Reason.lean). The legality fix for a missing result instance shows why these distinctions matter. A broad shape approximation would have rejected two provable cases. Test for the actual prerequisite. Keep failed earlier attempts observable after a successful retry. Unknown or malformed exception payloads must remain faults.

**P2 — deliver D17 next.** A [lifted coordinate](../Cleap/Meta/MonoTac.lean) identifies a binder within a particular generated form. It cannot by itself identify a source parameter across changes to the wrapper. Record the owning declaration, binder path or index and optional user spelling at creation, preserving a separate role and ordinal for generated parameters. Allow several lifted binders to point back to one source binder. Check alpha-renaming, shadowing and insertion of a generated continuation. Plan the edit with related lifting work where coherent. This is distinct from batching two near-root PRs under I8.

**P3 — pilot interior provenance only.** Capture origins before beta reduction. A binder may disappear, be copied or contribute to several later terms. Treat the map as explanation data with explicit missing or ambiguous origins. Erasing it must leave the lifted term, record key and proof outcome unchanged. Test a duplicated argument and a discarded one. Never make a display name an input to classification.

### [E13](reports/REPORT-E13.md)

* **P1 — preserve B7's independent generation test.** [B7Names](../Cleap/Bridge/B7Names.lean) and [B7NamesOne](../Cleap/Bridge/B7NamesOne.lean) deliberately derive with different sets of schedules in scope. Importing one ready-made proof into both would weaken the experiment. Permit a narrowly documented fixture exception or use two isolated test environments. Give any reusable B7 claims one provider, following [AddRefRec](../Cleap/Bridge/AddRefRec.lean). Do not extend that exception to production declarations.
* **P2 — remove the deprecated spelling on a stated compatibility boundary.** Verify no generated statements or examples still require `gn` or `gn_eq_num`, publish the replacement `KicsLean.num`, and check an old client before deletion.
* **P3 — keep the explicit check and CI coverage.** Throwing during import would also block the audit that can explain the conflicting homes. Prefer a diagnostic listing both providers and a check at the first command consuming a protected name. Reconsider import-time failure only if a real unchecked consumer can rely on ambiguous ownership.

## 6. Integration after I7, I8, I9 and CD1

**The final handoff is markedly faster in this sample.** I checked the final CI runs of the eleven code landings after #279 through #289 in landing order. I used the first timestamp of the build job, the last timestamp of the `all green` job and the GitHub merge time. These intervals omit queueing before build, earlier runs and review. They cannot establish a new approval-to-merge median. For the older baseline use the reconstructed 45.4 minutes in [merge log §3.6](integration/merge-log.md), which supersedes the hand estimate of 44.5.

| PR and final run | Build start to all green, min | All green to merge, min |
| --- | ---: | ---: |
| [#282](https://github.com/trbarbour/cleap/actions/runs/50763008592) | 5.6 | 1.2 |
| [#281](https://github.com/trbarbour/cleap/actions/runs/50764226912) | 8.2 | 0.8 |
| [#283](https://github.com/trbarbour/cleap/actions/runs/50769039939) | 15.5 | 0.9 |
| [#285](https://github.com/trbarbour/cleap/actions/runs/50772395035) | 6.4 | 0.7 |
| [#284](https://github.com/trbarbour/cleap/actions/runs/50774068890) | 12.5 | 41.5 |
| [#286](https://github.com/trbarbour/cleap/actions/runs/50785882331) | 14.6 | 0.6 |
| [#280](https://github.com/trbarbour/cleap/actions/runs/50788777050) | 17.0 | 0.4 |
| [#287](https://github.com/trbarbour/cleap/actions/runs/50792024362) | 7.3 | 0.5 |
| [#288](https://github.com/trbarbour/cleap/actions/runs/50815272053) | 18.3 | 1.0 |
| [#291](https://github.com/trbarbour/cleap/actions/runs/50831827027) | 6.4 | 0.6 |
| [#289](https://github.com/trbarbour/cleap/actions/runs/50833815166) | 6.0 | 0.9 |

Median build-start to aggregate completion was **8.2 minutes**. Ten of eleven landed within 75 seconds after that verdict. On #284 the [separate memo comparison](https://github.com/trbarbour/cleap/actions/runs/50774068816) finished at 10:44:29 UTC and the PR merged at 10:45:17. Its 41.5 minutes after the aggregate were almost entirely concurrent with another required check. Record time after the **last applicable gate** separately. The required GitHub check alone does not encode all of CM1.

### [I7](reports/REPORT-I7.md) and [CD1](trace/CD1.md)

Keep the tree-based store. All eleven build logs show downloads of a published store. #281 began at 08:53:17, one minute after #282 merged, using #282's run 50763008592. The same handoff recurs from #291 to #289. This directly supports removing the unconditional wait for a main push. It does not measure the counterfactual time saved. Keep the origin, successful-run and ancestry checks in [store-artifact.py](../scripts/store-artifact.py) and the cold fallback. Distinguish an artifact uploaded by a successful build from one eligible for reuse after the whole run succeeds.

Keep the parallel checks. The I7 zero-build example saved about two elapsed minutes at a cost of about five additional runner minutes. Optimise the longest chain of prerequisites before splitting another job. Publish the first complete I7.5 round with frozen-head approval, conflict work, store hits, all required gates and busy service time. Include withdrawn and superseded work separately. The last-job timings above cannot answer how long authors wait.

#291 supersedes the old documentation exemption. [CI](../.github/workflows/ci.yml) now checks changed paths and runs scripts even on documentation PRs. Keep the old-path check for renames and require the aggregate. A docs-only landing changes the Git tree without changing the build inputs and publishes no PR build store. Measure subsequent misses on these transitions before considering a more complicated cache key.

### [I8](reports/REPORT-I8.md) — confirm the exclusions with one correction

I would **retain the authorised dry run, leave live batching off and avoid an organisation move for the queue**. The earlier proposal assumed opportunities were common. Zero of 52 historical adjacent pairs passed. Even relaxing the classes leaves only two of the 46 pairs in the first window. Adjacency is an imperfect proxy for simultaneous readiness. Record actual eligible pairs at selection time without holding a singleton. If another representative round has no opportunity, park the experiment. Do not relax independence merely to achieve five trials.

* Keep the workflow, toolchain, audit, shared-file, dependency and 250-module exclusions for the dry run. Spell the workflow pattern as scripts under `scripts/` with the specified extensions. Ordinary Lean files elsewhere must remain eligible.
* **Fix a classification gap before live use.** [Audit/Library.lean](../Audit/Library.lean) now defines `mayImport`, including the permitted edges between source, runtime, generator and bridge. [integrate.py](../scripts/integrate.py) lists individual audit paths and a `Cleap/Meta/Audit` prefix. Neither catches this file. A change to the rule itself therefore passes the class filter, even if other criteria could reject that pair. Add it and a classification test. Prefer classifying new audit policy modules by default, with explicit exceptions for pure generated data.
* Preserve the candidate PR route adopted in #289. The head pin protects the tip. The first-parent and tree checks in `land_candidate` detect a base race **after** landing. They cannot prevent it. Maintain exclusive control of main throughout final verification and merge, including human merges. Treat a mismatch as an incident and stop. Never retry as if neither change landed. Test a moved base, a moved input head and an unrelated green check in the dry-run harness.

### [I9](reports/REPORT-I9.md) — measure the marginal cost of whole changes

Keep the separation of local membership facts from the leaf inventory. Require the leaf check for published claims about library membership. A local marker alone is self-asserted. Keep the constructivity checks on generated auxiliary declarations as well as the main structures.

The reconstructed median for 43 landings moved from 317 to 294 modules, far short of the forecast. These are import closures, not elapsed minutes. P19 illustrates the overlap. Four individual files reach 377–398 modules each, yet the entire change reaches 404 of 606. A high edit count multiplied by downstream size overstates the benefit of splitting any one file.

I would **measure a small separation of audit memo state from generator-facing state before restructuring Keys**. In I9's marginal analysis, removing Audit propagation alone takes three large changes below the threshold and Keys takes none. Replay those specific combined changes and measure build time, including audit and test startup. Preserve memo equivalence in both orders and the existing budget. Treat the 27 tooling-related test rebuilds as a separate low-risk opportunity. Stop if the new boundary adds conceptual complexity without shortening real runs.

## 7. Acceptance criteria for the next round

1. Pair the private-scrutinee examples while proving the result against the original source term.
2. Generate the closed shared-choice graph and reject a mutant that splits its identity.
3. Check a two-piece exclusion for addition and its neighbouring positive witness.
4. State exactly what a production consumer of H3 needs, then test identical repeated uses against that statement.
5. Publish the complete integration timings, including the additional gate on #284, and decide whether batching has an eligible workload.

These are proposed tests and priorities. The existing production refusals and merge procedure remain in force.
