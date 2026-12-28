# Independent Lean review after #1258 and #1260

28 December 2026 · [Main through #1312](https://github.com/trbarbour/cleap/tree/be9e3a710e05983cd126d2d6187236abf04083e6) · [Dispatch](TASK-LEAN-AFTER-1258.md) · [Handover](HANDOVER-LEAN.md)

All twenty assignments have results. [M143A](reports/REPORT-M143A.md) covers M152, M153 and M156 together. I reviewed reports and selected source, recounted M155 records and tested the deletion example below. I did not rebuild Lean or rerun benchmarks. Recommendations here leave decisions with Tim and merging with Claude.

## Reopen M145

[M143A](reports/REPORT-M143A.md) · [M155](reports/REPORT-M155.md) · [Decision as made](DECISION-M143-M146.md) · [Command records](../scripts/m155/runs.jsonl)

**I withdraw my recommendation to widen the intermediate rounds.** The previous trial had no losses at 60 facts. M155 found six direct losses in 9,000 deliberately large-number cases at that capacity. The table recovers five. On `back:293` a plan giving zero becomes unanswered. I checked the printed witness against the five inequalities. In particular x1 = 8 alone supplies more than the required 920,631,036,176 in the last guard. The wider search fills the 60 places with earlier facts and can crowd out the useful one. The checked 58-guard example separately refutes unconditional preservation.

**For Tim, approve M155's final-sum-only alternative** (table 1,024, rounds 128, final 1,024 bits) in place of the original M145 setting. Retain 1,024/128/256 on main pending that decision. The existing approval concerned the uniform setting and a specific timing cost. It did not address this newly observed loss. A bound on the final sum can be relaxed without changing which facts compete. The theorem protects direct successes. Whole-command resource behaviour still needs measurement on the landed code.

I grouped the 77 `time` records per setting by request and counted yes/no, including fallback.

| Setting | Direct | Settled | digits:17, single run |
| --- | ---: | ---: | ---: |
| Current | 34 | 57 | 233 ms |
| Final only | 43 | 59 | 223 ms |
| Uniform | 44 | 59 | 368 ms |
| Retry wider on selected misses | 44 | 59 | 531 ms |

Both new hard answers survive with final only. Of the additional 148 direct gains from retry in the fresh mixed set, the other route already answers 145. The three open cases are front:527, mixed:236 and back:718. Defer automatic retry. Its theorem about search answers does not reserve time for fallback. These commands ran once on a pre-#1295 base. The figures cannot settle a timing exception.

## What shipped

#1295 landed M143, M144 and M146. The finder settled 864/941 against 783, with no recorded loss. Seven double stops retained both causes. Both commands distinguish a stopped check from rejection and propagate interruption. The memory-limit test is synthetic. Names now come after settlement and before recording. The isolated file experiment recovered digits:9 in all 15 positions/runs and preserved the other five replies. The alternating follow-up differed by 93 ms. I consider the specific M146 rerun condition met.

The 227-request aggregate used the wider limits. Only the smaller final comparison isolates the shipped settings, and some planned quiet runs were curtailed. The two scaled Ada cases with extra work now answer where they previously failed. The shipped digits:17 median was 180 ms against 176. **No M145 exception was used.** Preserve the 100 ms reporting rule.

## Next command decisions

[LU6](reports/REPORT-LU6.md) · [M154](reports/REPORT-M154.md) · [M157](reports/REPORT-M157.md) · [M158](reports/REPORT-M158.md) · [M159](reports/REPORT-M159.md) · [M160](reports/REPORT-M160.md)

- **Try [LU6's desk tutorial](../scripts/lu6/TRY.md) now.** The scripted check matches all 12 replies. Keep the [answers](../scripts/lu6/ANSWERS.md) separate. Retain the explicit total as a named witness and show the newly available shorter form alongside. Reserve a genuine first-reader record before folding the patch into the tutorial. The half-hour estimate is untested.
- **M154.** Favour any-result support for nested and named sums, subject to a bounded expansion test and final name checks. It adds 32 answers on 34 new cases and none on the 20 existing fallbacks. I would accept the specific boxes (5,1) cost if reproduced (217 to 464 ms, still open) for that gain. Seek Tim's decision. A graph-generation limit is a fragile defence against repeated doubling. A valid proof can accompany a mislabelled witness. Test shadowing and numbering explicitly. Compare requested values separately before replacing M143's reader.
- **M159.** Favour selective internal packing after a normal-limit replay. It saved 16–34% on all 11 long applications with unchanged evidence. The timed commands had limits disabled. Retest dense-48-100, dense-80-35, dense-80-100 and dense-72-90 (+108 to +288 ms) with the selector running but packing disabled as a control. Taking the old checker path still costs the selection pass. Preserve the first error and kernel verdict, including near limits. No new public format.
- **M157 and M158.** Trial one user-selected quantity on demand. An exact repair requires both a necessary bound and a checked plan at that bound. All 120 infeasible examples yielded some amount. M157 used uniform caps, so repeat on main. Some divided guards yield no amount, and trying all 32 inputs took up to 14 seconds. M158's directional exclusion belongs to the single multiplier proof. In a split, combine only what all branches justify. Keep guard positions and value scope.
- **M160.** Prefer eager names and a retained proof from first demand for replay-required experiments. All 343 earlier replay gaps close for retained contradictions. Coverage also shifts, with 121 known only to shared and 784 only to kept. Neither candidate passed the whole plan. Keep shared as a comparison, avoid default changes and test the one-shot evidence improvement independently.

## Fixed orders and the next obstruction

[REP126](reports/REPORT-REP126.md) · [REP127](reports/REPORT-REP127.md) · [REP128](reports/REPORT-REP128.md) · [REP129](reports/REPORT-REP129.md) · [REP130](reports/REPORT-REP130.md) · [REP131](reports/REPORT-REP131.md) · [REP131B](reports/REPORT-REP131B.md)

**Seven fields now require 6,399–6,433 fixed orders.** [Cleap.Tests.REP129.next_bound](../Cleap/Tests/REP129Join.lean) closes the lower bound without a classification hypothesis. REP127 and REP128 complete the 14 and 21 longer lists. REP126, REP131 and REP131B exclude 18 + 168 + 124 = 310 representatives. The earlier 220 count agrees with Lean but the bound bypasses the extra run filter. REP130's 185 middle combinations provide an independent weight method. Retire the two-surplus search. Try 1,960 tails and a fresh upper-bound construction in parallel.

### Why three spare words are different

Here is an independent counterexample to naively extending [REP82](reports/REPORT-REP82.md). Start with 0123456. Make four words by swapping one adjacent pair at a time, using 01, 12, 34 and 56. For each omitted field, delete it from all four words and remove one copy of the increasing remainder. Such a copy exists because the pairs cover every field. The three words left at each omission are compatible. Double deletion subtracts the same increasing word in either order. I checked all 21 overlaps directly.

They cannot come from three global words. Every global word would have every field. Each of the four comparisons must be reversed in exactly one global word. Each two comparisons can be observed together and never reverse in the same word. That requires four distinct words. This example concerns compatible data alone.

### A route for actual covers

The following is a proof proposal for Claude to check. Use [REP81](reports/REPORT-REP81.md) after cleaning. Encode a word by binary questions about field presence and ordered precedence (false if either field is absent). A question involves at most two fields. Wherever a question varies among three words, one occurrence has the minority answer. Classify varying questions by whether the same occurrence is exceptional.

1. The marginal and pair tests are well-defined by compatibility. Transitivity is local because three questions use at most six fields. If there are at most three classes, assign one slot per class, fill remaining slots by majority, and preserve constants. On every deletion these rows agree up to permutation including repeats. Reconstruct each global ordered subset by checking presence, comparisons and transitivity locally.
2. Four distinct classes require **every** choice of one representative per class to cover all seven fields. Otherwise the four exceptions must fit in three local occurrences. Two varying presence questions in different classes would use at most 1 + 1 + 2 + 2 fields with two more classes. Even in the same class, the other three representatives must cover exactly the six fields complementary to either singleton. Hence at most one presence question varies.
3. Every field must occur in a varying representative. A constantly absent field cannot occur in one. Thus at least six fields are always present wherever visible. For such an x, restrict the actual tails to those avoiding x. For every deletion m different from x, no spare word there avoids x. Each required word avoiding x therefore occurs exactly once. With the empty tail present this gives a tight face, contradicting [REP94](reports/REPORT-REP94.md)'s maximum of four.

This would force gluing for actual covers despite the counterexample. It would not yet exclude three global surplus words. Keep the empty-tail and cleaning hypotheses explicit.

## Other proofs and integration

[REP132](reports/REPORT-REP132.md) · [REP133](reports/REPORT-REP133.md) · [REP134](reports/REPORT-REP134.md) · [REP135](reports/REPORT-REP135.md)

Use nine tests only under REP132's Most. The bounded search found no separating pair, while 62 of 64 environments now have proofs. Move to more runs and a third field. REP133's disjoint exact failure paths invite a nested-type extension. REP134 isolates editor annotations, so test a narrow reader change before proposing public adoption. REP135 supports shared arguments. Extend to two inputs and separate fuel obligations without changing the generator.

[Integration §3.26](integration/merge-log.md) records a 40-minute median wait and 123-minute maximum. Keep bounded batches, stagger expensive certificates and reserve exclusive timing slots.
