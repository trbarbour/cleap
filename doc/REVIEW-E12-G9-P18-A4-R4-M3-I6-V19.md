# CLeaP design review after #259

Reviewed through [main at e8e088ec](https://github.com/trbarbour/cleap/tree/e8e088ec983faac388ded5f765233d820a6c776f), including the landings of #258 and #254, and separately [#275 at d53f2008](https://github.com/trbarbour/cleap/pull/275). This is a source, proof statement, fixture and CI review. I did not rebuild Lean locally. Recommendations here do not amend the design or the merge rules.

**The strongest result is M3.** A client changed the relation it computes and obtained a readable graph, coverage, a witness and two different checked reasons for exclusion without changing a generator. That is good evidence for the separation of meaning, search and checking. The next test should vary the result with the public environment. In contrast, the higher-order validator now understands substantially more programs, but still lacks the theorem that would let it decide production acceptance.

**Hold #275 at the reviewed commit.** Fix the coverage failure and both reader defects below. Keep V19 in comparison mode. **For integration, measure time spent waiting for each prerequisite and pilot two independent PRs in one tested candidate.** Keep one writer to main. A faster compiler alone would leave most of the observed delay.

## 1. Where the time goes

[REPORT-I6](reports/REPORT-I6.md) and the [merge log](integration/merge-log.md) justify the concern. Median minutes from opening to merge went from 25 over 37 baseline PRs to 136, 65 and 69 in the three rounds. Round 3 excludes the held #254 (840 minutes). The slowdown persists even with that exclusion. Round 3 was better than round 1. The figures include development and review and cannot isolate the queue policy. The sharper warning is the jump from 22 to 44.5 minutes **after approval** between rounds 2 and 3.

I checked the final GitHub build logs against merge timestamps. Here are the seven landings after #267, in order. Times are UTC, rounded to minutes. The last column measures elapsed time after the build job, including any other gates. It need not be idle time.

| PR and final CI run | Build job | Merged | Minutes after build |
| --- | --- | --- | ---: |
| [268](https://github.com/trbarbour/cleap/actions/runs/50675925508) | 20:28–20:41 | 20:45 | 4 |
| [269](https://github.com/trbarbour/cleap/actions/runs/50679570241) | 21:03–21:13 | 21:18 | 5 |
| [270](https://github.com/trbarbour/cleap/actions/runs/50682567580) | 21:31–21:47 | 21:52 | 4 |
| [272](https://github.com/trbarbour/cleap/actions/runs/50686625253) | 22:10–22:18 | 22:26 | 8 |
| [271](https://github.com/trbarbour/cleap/actions/runs/50689746582) | 22:39–22:49 | 23:24 | 35 |
| [273](https://github.com/trbarbour/cleap/actions/runs/50694506793) | 23:26–23:33 | 00:20 | 47 |
| [254](https://github.com/trbarbour/cleap/actions/runs/50703890917) | 00:54–01:10 | 01:11 | 1 |

From #267 merging at 20:08 to #254 merging at 01:11, about **303 minutes** elapsed. Summing the unrounded job intervals gives about **79 minutes** of final PR builds. Roughly 104 minutes followed those builds and 120 preceded them between landings. Even halving those builds saves at most about 40 minutes on this sequence if everything else stays fixed, less when another gate runs in parallel. Main builds, refresh preparation, reviews and decisions are in the remainder. Charging it all to cache waits would be a mistake.

Two cases explain why counting rebuilt modules is inadequate. Both #271 and #273 rebuilt zero jobs. On #273 the [memo comparison](https://github.com/trbarbour/cleap/actions/runs/50694507135) ended at 00:18:47, less than a minute before merge. On #271 the [refreshed comparison](https://github.com/trbarbour/cleap/actions/runs/50689746580) finished at 00:32:50, **after** merge. The log records the latter as a procedure slip. Under today's [CM1](CHECKS.md) rule, record the prior successful head and evidence for the clean-refresh exception whenever relying on it. Never infer eligibility from a green build alone.

Two small corrections for the next log. The eight printed round 3 front times sort to 1, 28, 33, 34, 36, 52, 52, 59, giving a median of **35** from the table. Also a front interval starting at the later of approval and the previous landing cannot exceed approval-to-landing, yet #265 shows 38 against 0. Distinguish preparation before approval from service after it. Count approval only on a frozen head with all required checks complete. A late commit like #268's invalidates readiness.

### What I would change

1. **Keep the store and a single integrator.** One refresh per landing beats repeatedly refreshing the whole queue. Keep the current wait for a changed Lean base as a default while measuring it. Of 364 rebuilds outside the PR's own downstream set, 346 came from one A4 run. On the same tree I6's warm run built 395 jobs in 20.5 minutes and the cold run 705 in 17.8. Neither observation supports a universal speed claim. Keep cold and warm executable-output tests after #258/#263, and panic-abort in both workflows after #262/#273. A passing cold build cannot exercise restoration.
2. **Instrument the next round before buying a remote store.** Log base and head, review completion, main build end and cache publication, refresh request, runner start, restore hit and actual base, build end, last required check and merge. Record why each wait occurred. Report median and slowest cases, ready queue length, landings per busy hour and total runner minutes per landing. Keep the 60-minute escalation rule, but also investigate a growing ready queue even below that median. First automate launching the next eligible refresh and landing after the last gate. A remote store can remove duplicated work only for matching inputs. It cannot cure transitive invalidation or a long memo comparison. Require measured savings and isolation of trusted writes before introducing credentials.
3. **Yes to a bounded batching trial, subject to Tim adopting the rule.** Select at most two already reviewed, independent leaf changes ready together. Never delay a ready singleton to fill a batch. Exclude workflow, audit, toolchain, near-root, overlapping and dependent changes initially. Build one integration PR on a recorded base with both exact heads, inspect the combined diff and run all gates for the union. Recheck all three revisions and the candidate immediately before landing the tested tree atomically. Link both reviews and preserve attribution. Close the originals as incorporated only after verifying main. If separate PR merge records are essential, keep singletons until a queue can guarantee equivalent tested prefixes. A passing union does not certify either intermediate tree.
4. **Split on failure or change.** Retest singletons against the current base. Stop on red main. Compare matched pairs against serial landings including retests, time to first and second delivery, and runner minutes. Continue only if throughput improves without worse tail waits or missed checks. Do not count hypothetical savings from batching #271 and #273, which are precisely the changes I would exclude.

The longer-term design lever is import fan-out. Use measured rebuild sets to identify a frequently edited implementation imported by many unrelated clients. Move it behind a narrower import boundary and repeat the same edit. Splitting files while every client still imports the aggregate buys little.

## 2. Higher-order programs and the pending PR

[I6](reports/REPORT-I6.md) establishes the refreshed V18 comparison after #254. [V19](https://github.com/trbarbour/cleap/blob/d53f2008ad1a7e276c75e260aa736be6804e16aa/doc/reports/REPORT-V19.md) distinguishes an unknown receiver from a known bad use and represents the receiver and arrow structurally. Keep both decisions. Of 46 previously missing records, 39 now validate. Six uses through `forward.L` and `Admissible.apps.G` remain. Adding the new `headApp.G` fixture gives 558 validated, 5 failed and 8 missing over 571 bodies. These are reported comparison counts. The production checks remain in force, including for the new disagreement on `List.zipWith.G` alongside `filter.G` and `lamRec.G`.

### Before merging #275

* **Restore audit coverage.** The [failed job](https://github.com/trbarbour/cleap/actions/runs/50717305737/job/156501299389) completed compilation but E6 examined 3,495 of 3,497 expected declarations. Both missing names come from `#logic_summary Cleap.Bridge.V18Lams.apply2` in [V19Tests](https://github.com/trbarbour/cleap/blob/d53f2008ad1a7e276c75e260aa736be6804e16aa/Cleap/Bridge/V19Tests.lean). The command creates `.summary` and `.origins` in a module downstream of `V18Tests`, which itself imports `AuditAll`. A name in the V18Lams namespace does not put the declaration in that module. Emit once in an audited fixture upstream of the aggregate, preferably V18Lams if its imports permit, and consume it in V19Tests. Verify both declarations are actually visited and attributed after regeneration. Adding the downstream test to the aggregate would introduce a cycle. An exemption or pin change alone cannot fix this.
* **Use a single renaming on the whole occurrence.** In [PairTarget](https://github.com/trbarbour/cleap/blob/d53f2008ad1a7e276c75e260aa736be6804e16aa/Cleap/Meta/PairTarget.lean), `renumberLams` changes `Occ.scope` alone. The reader starts at zero per body, whereas `freshLam` advances across units. Traverse lambda references inside value receivers, including both choice arms, even on an occurrence whose own scope is empty. Preserve arrow indices. Test two units each introducing a lambda, direct and choice receivers in the second, then swap one receiver to the earlier unit. The valid case must agree and the swap must fail. Longer term, justify the correspondence with binder sites independently of the record under test.
* **Close the false acceptance first.** On direct application of a function choice, `readSpine` treats failure of `basePath` as permission to recurse on the argument. An unowned supply such as `[]` can then disappear without an occurrence. Separate “ordinary argument” from “supply whose owner cannot be established” using the same supply-position test as the ordinary path, retaining the full application context. Refuse a known violation, return no record for unsupported analysis, and never silently accept. Test valid ownership, literal empty supply and capture of an outer supply on both application paths, with a later arrow too. These are validator faults. They do not demonstrate a production regression.

Resolve the two review threads on the corrected head and rerun coverage, the parallel comparison and ordinary CI on the integrated revision. Keep the production verdict comparison independent of the records being regenerated.

### Decisions on V19

1. **P1 first, with an adequacy obligation.** Generate invocation and matcher evidence from the actual equations. An empty invocation relation satisfies uniqueness vacuously. Require every operational invocation to be represented, including its depth, site and supply, then prove uniqueness at the level the consumer actually requires. Similarly connect matcher alternatives to the selected continuation. Test a deliberately omitted invocation as well as a double invocation. J7 for `recLS` and J8 for the number matcher leave list matchers and copied lambdas open. Take one list example all the way to a theorem that validator acceptance plus these facts implies the support invariant guarded by G3. Keep G3 until that implication holds for the exact admitted class.
2. **P2 next.** Index instantiation by the remaining arrows and prove composition through partial application and return. Forwarding a parameter preserves its identity, captured environment and consumed prefix. It allocates no new lambda. Use `apply2` to reject binding a second-arrow summary at arrow zero. Require both shared and separate forwarding tests, including I6's negative cases. Also distinguish exhausting `retCheck`'s depth budget from discovering a non-lambda. Today depth zero on a further link yields `returnNotLambda`. A longer valid chain should report an analysis limit, as the choice cap already does.
3. **Defer P3.** An element selected from a list needs a condition on every reachable element at the relevant arrow. A caller must supply checked evidence for that condition. Until there is a client that can discharge it, keep the explicit unknown. If introduced, mark the result conditional, test a heterogeneous list with one bad receiver, and test failed registration followed by retry.

## 3. Graphs, witnesses and negative evidence

### [G9](reports/REPORT-G9.md) and #273

The crucial invariant is that a binding extends one environment under one valuation. A deterministic dependent binding consumes no new choice root. A shared choice does. The [dependent examples](../Cleap/Bridge/G9Dep.lean) and the hand C3 result establish different milestones. Generation for C3 remains open.

* **P2 has highest semantic value.** Add the telescope entry, footprint and pair reader together. For a shared binary choice used twice, generate the equivalent of `∃ z, (z = 0 ∨ z = 1) ∧ result = (z,z)`. Two independent disjunctions would admit the mixed pair. Require the generated theorem to exclude both mixed pairs and a control with two independent choices to admit them. Keep the single valuation through the completeness proof.
* **P1 and P3 should reuse the same telescope.** Extend numeric inputs when a client needs them. Test a dependent binding after two private binders, shadowing and permutation of public inputs. Move E10's mutant to a genuinely unsupported shape before enabling its old example. Preserve the purpose of the U2 and M1 refusal tests as well.
* **Keep public observations total for now.** [G9Observe](../Cleap/Bridge/G9Observe.lean) separates bottom from a pair of bottoms in the order. Equal projections do not prove contextual equivalence. For a partial interface, define a relation stable under substitution and every admitted eliminator, and prove agreement on total observations. A strict pair match would distinguish the two immediately. Revisit the target representation before admitting that operation.

The #273 fix matters beyond CI. A monadic extraction inside a Boolean conjunction may run before the guard. Use a separate shape check before partial expression projections, preferably a reader returning the components as data. Keep a negative number-binder fixture in a cold build. A default returned after panic can make a refusal test look successful.

### [A4](reports/REPORT-A4.md)

Root-directed search fixes the loss of a second enabled proof when the first proposed tree has a disabled root. Root restrictions apply at the top. The subproof library remains fixed. [`findRefutN_support2`](../Cleap/Bridge/AbsCases.lean) gives a constructive completeness result for a multiplier vector with at most two nonzero entries, for arbitrary dimension. The bound counts **rows**, not unknowns. With three necessary rows a failed search still says nothing about satisfiability.

1. Publish the proposed rule inventory with both scopes of `guardJoint`. Check coverage against the constructors and include demand, evidence changes and the exactness condition. Explain how a disabled root can occur below an enabled one.
2. Report which enabled searches lack an exactness guarantee **at this input**, including the checker used. Derive that list from the same decisions as the status. Removing a root weakens the question. It cannot retroactively establish absence under the old table. A hint is a candidate for checking. Keep “no certificate found”, “no rule applies” and a checked exclusion distinct.
3. Retire `libAV` and its checker after migrating the remaining R3 compatibility tests and checking external uses. Retain `Cert.toX` and a preservation test. A translation of accepted proofs gives no converse completeness theorem. Keep the leaf-only restriction on transfer of exactness.

Track A4's private-result case mismatch separately. Minimise the example to the same case split returning either the public input or the private scrutinee. Inspect the binder mapping and generated pairing target before extending search. Keep the two-private parity test, since a one-private instance can already fail by interval bounds.

### [R4](reports/REPORT-R4.md) and [M3](reports/REPORT-M3.md)

[WitnessLaw](../Cleap/Bridge/WitnessLaw.lean) separates syntactic applicability from a decision under a total environment. The structural reader over an arbitrary context and the small binder-specific interpretation also preserve reduction for the command. Keep this split. The [M3 client](../Cleap/Bridge/M3Client.lean) returns the successor of a bounded private number and tests a different binder order. A witness comes from a source law even when the execution budget is zero. Keep cuts visible beside the logical answer. A proof of existence makes no promise about time to enumeration.

* **R4 P1 and P3 — adopt.** For a result equal to a public variable, exclusion follows from disagreement with its total value. Test equality, inequality and an unreadable expression. Failure to read a term supplies no negative evidence. Generate a readable existence theorem from the law and graph equivalence. Specialise to `lo ≤ hi` only for the corresponding interval, with both directions proved. A positive branch should still expose the executable witness separately.
* **R4 P2 and P5 — one optimisation.** Share the leading-atom summary within a proposal call first. Before widening reuse, prove agreement on the actual chain, binder interpretation and relevant environment entries. Separate a reusable syntactic analysis from evaluated bounds. Run the same body at two environments with opposite feasibility in both orders. Keep checker replay independent. A cache hit must never become a new premise of soundness.
* **R4 P4 — superseded.** [AUDIT2](trace/AUDIT2.md), [AUDIT3](trace/AUDIT3.md) and [CM1](trace/CM1.md) change the cost picture. Check 1 fell from 879,384 to 25,545 in the reported units. Check 3's paths now account for 147,278 of roughly 214,000. Do not split the old bottleneck. Profile wall time before optimising paths, and preserve the actual diagnostic path as well as the verdict. Keep comparison with the reference walks in both root orders.
* **M3 P1 and P2 — adopt now.** Say “result at the lower endpoint of the private unknown’s interval”. At inputs 1 and 3 the endpoint is 1 and the result is 2. Update M1 and M2 message pins deliberately. Render the checked image bound, or the unique preimage and first failing source guard, from the evidence. A failing guard at one preimage is conclusive only if every possible preimage has been covered.

**M3 P3 — make this the next acceptance test.** For `lo ≤ y ≤ hi` returning `y + lo`, distinguish the unguarded image `lo ≤ v` from the feasible lower bound `2 * lo ≤ v`. The readable graph can say `lo ≤ v ∧ lo ≤ v - lo ∧ v - lo ≤ hi`. Establish the image condition before reconstructing the natural-number preimage. Truncated subtraction in isolation loses information. Prove equivalence to `2 * lo ≤ v ∧ v ≤ hi + lo` and obtain the witness `2 * lo` when the interval is inhabited.

| With lo = 2 and hi = 4 | Expected evidence |
| --- | --- |
| v = 1 | Outside the image of adding 2 |
| v = 2 | In the image, but y = 0 violates the lower guard |
| v = 4 and 6 | Both endpoints have witnesses |
| v = 7 | y = 5 violates the upper guard |

Add zero offset, singleton and reversed intervals, reordered binders and zero budget. Require the graph, witness and exclusions to agree. A useful subsequent test is a non-injective result such as `max y lo` with a domain allowing values below `lo`. It requires reasoning over a whole fibre. Do not generalise the single-preimage argument by choosing a convenient representative.

## 4. Who owns a declaration or an obligation?

### [E12](reports/REPORT-E12.md)

Adopt both proposals. Give the owner of `Cleap.Std.add` a small bridge module providing `add.toRef_rec`. Require pairing clients to import it. The registration guard prevents recording an existing declaration twice. It cannot choose between independently generated declarations in sibling modules. Test both import orders for the same declaration home and attribution, then reject competing providers. Avoid placing all derived lemmas in one umbrella import, which would increase the rebuild fan-out discussed above. Retire `gn` in a planned statement migration with an explicit compatibility note. Its current definitional equality to `num` removes the mathematical urgency.

### [P18](reports/REPORT-P18.md)

1. **Update Q24 for keys only.** [Keys](../Cleap/Meta/Keys.lean) now classifies at the source and retains attempts. Distinguish the internal future-frame hypothesis for each recursive knot, the public obligation after the wrapper discharges it, and actual use of an extension. Every one of the 61 future-form groups has a knot obligation. Only `rec1Last` used an extension. “Unused” cannot mean “nothing owed”. [The occupied-frame example](../Cleap/Bridge/P18Tests.lean) explains why vacuity belongs to a call site. Do not turn a fact about one caller into a reusable property of the callee.
2. **Extend typed reasons incrementally** to mono, legal, good and typed. Share attempt tracking, exception transport and presentation while keeping connection-specific reasons. Preserve unexpected failures as faults, even when a later attempt succeeds. Check that changing wording leaves classification unchanged and that a malformed tag cannot become an ordinary unsupported case. Consolidate the three copied paths as the second implementation establishes the common interface. Leave P18.4 parked until a real client exercises it.
3. **Add source provenance for people.** Preserve a stable binder identity through lifting, with an optional source name and span for presentation. Test shadowing and generated binders. Avoid using a pretty name or an intro name as evidence of identity or a stable classification key.

## 5. Suggested order

Fix #275 and keep its validator observational. Instrument integration immediately. Take the public-offset client through the existing graph and evidence interfaces, then generate G9's shared choice with the mixed-pair regression. In the higher-order work, prioritise a single complete proof from accepted record to safe use over reducing the missing-record count. The project gains more from an explicit theorem connecting two existing layers than from a larger collection of examples on which the layers happen to agree.
