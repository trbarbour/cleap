# Lean review through the proposals in #430

[Main at 6648170](https://github.com/trbarbour/cleap/tree/6648170ba8bb6f35758e54a5dd07a00d50c3039a) · follows [the review through #413](REVIEW-LEAN-THROUGH-413.md) and [the architecture consolidation](ARCHITECTURE.md#what-lean-took-from-the-cubical-pilot). Two changes reviewed separately were open at this snapshot, [#428 at f4b1630](https://github.com/trbarbour/cleap/tree/f4b16305d2aaca80246a44cef4c6298044562c3b) and [#430 at 33c9e60](https://github.com/trbarbour/cleap/tree/33c9e6084950d25ba769a35f9dea372e90e18cee).

**Give Claude Code [REP1](TASK-REP1.md).** Use uniqueness to prove agreement of concrete conversions for C6. Keep the public scope of counting, Lean 4.36.0, L13 and D29. For the solver, measure the existing sum checker on the actual queries before expanding the case language. I support the undeclared-name refusal in #428 and the blocker parsing repair in #430. The latter's proposal to reuse builds across documentation changes needs a separate decision.

I compared the reports and diffs with selected Lean definitions, tests and integration scripts. I recounted the I17E transition tables, checked the M12 arithmetic and enumerated a small split example below. Lean was unavailable in this workspace. The Lean runs, CI measurements and external solver classifications cited below are reported evidence. The new examples and proof obligations are proposals unless identified as existing tests.

## 1. C6 and the first use of a universal property

**[C6](reports/REPORT-C6.md) P1 — accept at the stated scope.** For a fixed closed term and value, count exactly consumed alternative lists. The two inverse laws give multiplicity, `events_places` supplies ordered provenance, and `trace_iff_derives` gives the ordinary meaning after forgetting. The fixed-decision argument suffices for the last result. It would count arbitrary assignments to unobserved choices if used naively for the first. The busy-cell case and the invariant for untouched regions in [TraceSim](../Cleap/Bridge/TraceSim.lean) explain where the extra proof work went.

Two open items in the earlier review are now covered. T8 distinguishes exhaustion from a cut with equal empty output. T10 catches a numbering fault that replay accepts. Keep the distinction between a mutation of the model translation and one of the production generator. The eight-result compensating mutant is still useful because even comparing all lists of alternatives misses the wrong places.

**P2 — yes, before recursion, with an additional obligation.** A comparison at generation time would establish one side of the argument. Here are the actual endpoints.

| Link | Current evidence | Needed for a generated query |
| --- | --- | --- |
| Written program to C6 term | [Tests](../Cleap/Tests/TraceCount.lean) supply terms by hand | Independent reading of the intended binding structure and sites, or an explicit claim conditional on the supplied term |
| Emitted lift to `program gen e` | Eight examples, including three comparisons at level 2 | Check the specific lift at the levels claimed |
| `program gen e` to `program kics e` | [Runtime](../Cleap/Bridge/TraceTranslation.lean) supplies operations. The generated pairs use `Prod.L` and the reference uses `Pair.L`. | Relate their probes, completed values and decisions. Parametric translation alone gives no such theorem. |
| Reference derivations to traces | [TraceCount](../Cleap/Bridge/TraceCount.lean) proves both inverses for the fixed translation | Use the same reader and independently check the source places |
| Derivations to a reported count | [C5](../KicsLean/CountDerivations.lean) and C6 under their search premises | Establish the relevant enumeration, ground and exhaustion hypotheses on the client side |

The precise benefit of uniqueness is that two routes into the reference fibre agree if reading each gives the same trace. Existence of a correct route is the substantive work. With a different source-site assignment even the same alternatives can describe the wrong demand. REP1 tests both facts on shared and independent pairs. Its other client, forgetting a bag to a membership set, tests the universal property appropriate to a loss of information. A general conversion registry or a choice of canonical representatives would add commitments neither client needs.

For recursion later, distinguish an evaluator that runs out of fuel from a semantic refutation. Revisiting a busy cell warrants a specific operational rule and proof. It does not by itself prove absence at all larger fuels. Establish stability for completed traces before considering counts over a recursive fragment.

## 2. Recognition and execution

**[G17](reports/REPORT-G17.md) and A12.** Accept both parts. T7 is the most useful boundary test. Moving the binder forward can preserve both the graph and the program equation (`places_same_graph`, `places_same_program`). The source terms still differ (`places_apart`). Maintain that independent comparison even if the graph generator is simplified. The source order matters when several private names lie behind a guard.

[The combined tests](../Cleap/Bridge/G17Review.lean) address the earlier requests about aliasing, an unread field, a failed guard and repeated use of one unknown. At level zero the projection can give a result while the match cuts. At positive levels equal values can coexist with an extra failing alternative. These facts preclude using the value theorem to promise identical search behaviour. Retain the refusal of a further application of a projected function until its demand and supply obligations are specified.

**[V28](reports/REPORT-V28.md) §6 — extend the comparison in two steps.** [`functionFault?`](../Cleap/Meta/PairTarget.lean) checks the arms in both directions by constructor. This addresses omissions and duplicates even with the old class diagnostic bypassed. The class still writes the expected text. The stricter refusal of an equivalent catch-all is reasonable for generated code with a prescribed form.

1. Cover the remaining unit arms first. Keep the writer independent of the body being checked. Mutate a formerly site-free arm while leaving the accepted `cons` arm and both matcher functions untouched. Require rejection with the corresponding old class check bypassed.
2. Check the fuel match next. Keep its zero and successor behaviours separate. Change the level supplied to the recursive call while preserving a small observed output. Exercise the same bypass and the unchanged accepted units. Only then shorten the trust list.

This protects the G3 exception for the current class. Its events are calls. Relating those calls to C6 choices would require a separate theorem about which calls demand fresh decisions.

## 3. [M12](reports/REPORT-M12.md) and the next solver change

The accounting closes. Of 1,304 previously open systems, the two passes found 250 and 24 more witnesses. The remaining 1,030 comprise 112 satisfiable and 918 unsatisfiable by the report's external classification. [`boundedShares_ok`](../Cleap/Bridge/M12Trial.lean) constrains raises. In [M9Cases](../Cleap/Bridge/M9Cases.lean), `trial_found` relies on checking the point, `searchLast_of_found` preserves earlier successes and `searchLast_refuted` keeps refutations with the checked search. These are the right boundaries for a heuristic. Changes to the common queue still deserve the whole-outcome comparison.

| Proposal | Recommendation |
| --- | --- |
| P2, enable `freeN` | Recommend first where sums are useful. Document [`gap` and `gapSum`](../Cleap/Bridge/M12Client.lean) together. Keep rule selection explicit. |
| P1, add a sum leaf | Measure the incremental benefit **over a table with both rules**. Reuse the existing multiplier checker. Start with root guards and add a branch leaf only for cases that need local bounds. |
| P3, cycles before climbing | Benchmark separately. In particular try early cycles in witness-only trials where no refutation certificate is returned. Check timing on ordinary successful systems as well as long climbs. |
| P4, defer a separate three-variable certificate | Agree. Of 151 unsatisfiable cases in that group, 105 have two-guard sums and 43 have three- or four-guard sums. Investigate the remaining three individually. |

**Why the baseline matters.** The pair proposer reportedly handles 719 of the 918, and elimination 913 **including** those 719. That leaves 311 or 117 open respectively if the proposals all replay in the table, including the same 112 satisfiable systems. The extra opportunity from the larger sums is 194. Those are projections from the experiment. Run the actual table, checking multipliers on the original guards and measuring time to produce and check certificates. A sum found on the root guards duplicates work available to `freeN`. A sum using a branch premise can provide a genuinely different result.

**A control for branch premises.** Over naturals take

```text
1 ≤ a + b       a ≤ c       a + c ≤ 1       b ≤ d       b + d ≤ 1
```

All four variables equal to one half satisfy the rational relaxation, so no nonnegative combination of the original inequalities alone gives a linear contradiction. On the branch with a at least one, adding the two inequalities involving a and c gives twice a at most one, a contradiction. The other branch uses b. I checked all 81 assignments in the range zero through two, with no solution. The upper guards bound each variable by one, so the enumeration covers all natural solutions. This is a mathematical control, with no assumption that today's search leaves it open. This tests the checker even if an existing tactic also solves it. Drop the last guard and the right branch admits (0,1,0,1). A certificate borrowed from the left must fail there. Reconstruct bounds from the current point in `Step.next` and never accept a proposed bound without its justification.

**Cost.** The two new passes allow 200 turns each. For the “too many ways” group the reported median rose from 1.9 to 4.9 seconds. In two groups the medians exclude a timeout each. Report timeout counts with quantiles and charge the probes made on the common fast path. In `look`, cycles currently follow a climb that ran out of steps. Moving them ahead of every climb could penalise easy witnesses and change certificate preference. Keep the old certificate order for the first comparison. Raising the diagnostic recursion depth to 16,384 repairs one example. Prefer a bounded rendering of the reason and case count if larger frontiers again exhaust the printer.

## 4. Modules, audit and integration

**[I22](reports/REPORT-I22.md).** The useful result is that Equality now relies on public laws and the running examples are separate clients. The final rebuild counts for the Search edit went from 660 to 656, for the Meaning proof from 655 to 655, and for the law from 655 to 658. A single faster batch establishes no speedup. Before converting `WellScoped`, identify a complete path of module clients and the private edit it would isolate. Reuse the three edits and the tests that deny private access. Avoid broad conversion on the strength of import counts alone.

**[I23](reports/REPORT-I23.md) and #428.** Keep lazy construction of paths. The four alternating pairs averaged 98.8 versus 63.9 seconds for the last audit step. That observation applies to the first change. #428 separately adds the approved refusal. Its `groundsOf` marks undeclared names, partitions them from declared axioms, and gives a dependent root profile `beyond`. Both check 3 and the generated-type audit report them. Keep separate memos for the two walks, test both traversal orders and retain the mixed forbidden-axiom case. A declared constant whose body was withheld is a different test. The synthetic undeclared-name fixture exercises a defensive boundary of the audit, with no evidence here of ordinary kernel acceptance of such a proof.

**[#430](https://github.com/trbarbour/cleap/pull/430).** The numeric parser fixes the stale hold on “PR 409”. The implementation releases a hold when the referenced PR leaves the open set. That includes closure without merge. This matches the documented scheduling hold. For an actual source dependency check inclusion separately and add a closed-unmerged control. Keep the distinction visible to the coordinator.

The proposed log reports 14 of 18 within 45 minutes including planned waits and all 18 within 37 minutes excluding them. Six of eight early builds served a run. The two misses involved documentation. Keep CB3 unchanged pending Tim's decision. First replay #407 and #409 in measurement mode. Distinguish reuse of compiled outputs from reuse of a green verdict. For a trial, compare the complete tree difference including deletions, modes and both names of a rename. Reject changes to build inputs, pins, workflows and unknown paths. Use the shared routing policy, test a source renamed into docs, and rerun the checks for the actual head and base. Preserve the per-commit main check. Do not extend this experiment to skipping the next integration run. The log still lacks the planned range of early-build outcomes.

## 5. Foundations and order

The merged [I17E](reports/REPORT-I17E.md) resolves both requests in the previous review. The old-body reuse path in [Transitions](../scripts/nat-recursion/NatRecursion/Transitions.lean) now checks dependencies, and the paired examples include the disappearing `middle → leaf` dependency and the positive control. I regrouped [the table](../scripts/nat-recursion/evidence/definitions.tsv) by arm. Each has 137 convertible, one proved equal, 90 different and 403 incomparable, with zero recorded claims over the last two groups. The [refreshed counts](../scripts/nat-recursion/evidence/counts.txt) show 707 RC modules and 727 open claims over the report's seven causes. These supersede the earlier snapshot. Keep the release decision separate from these experimental results and rerun on the proposed port.

Start REP1 with the fixed reader and the two generated clients. The quotient proof can proceed separately. In parallel, compare the existing solver tables and finish the remaining V28 checks before broadening the exception. Leave changes to CI safeguards, the production toolchain and upstream contact to Tim.
