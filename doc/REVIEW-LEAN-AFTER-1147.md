# Independent Lean review after #1147

27 December 2026 · [Main through #1199](https://github.com/trbarbour/cleap/tree/087b1f369ed54d39dcb70968ec6951830119a4de) · [Dispatch](TASK-LEAN-AFTER-1147.md) · [Handover](HANDOVER-LEAN.md)

The previous dispatch has results, including the work on the command itself in LU4. This is a review of reports, selected source and recorded data. I did not rerun Lean or the benchmarks. Recommendations below leave public decisions with Tim and integration with Claude.

## The first user

[LU3](reports/REPORT-LU3.md) · [LU4](reports/REPORT-LU4.md) · [M137](reports/REPORT-M137.md)

Keep the separate `#logic_neg_find` that Tim chose (#1154). The bounded M113 descendant of M30 earns its place. On LU4's 299 occurrences it gained 32 answers without losing one. It answered all 78 scheduling weeks within 0.41 s each. On LU3's desk problem it answered all 20 trials including five held back, within 1.4 s each. The table command stopped on 13. These are author exercises. Get a first independent walkthrough before inferring how easily someone can write the problem.

1. **First extend the value equation.** LU4 sends 49 value requests to the table. LU3 can't answer whether Ada can work seven hours in all. Use M56 for the sum in a private variant. Check a positive witness and a refutation on the original expression. A refutation using either direction of the extra equation excludes only that value. Keep the table and its cuts available, preserve the all-rules route and keep [exact integer bound tightening](DECISION-M48.md) within its agreed scope.
2. **Recommend the grouping warning to Tim.** In LU3, `g &> x <|> y` correctly lets Ben work three hours despite the two-hour guard on the first alternative. Point to the unparenthesised boundary in the definition and show both repairs. Respect explicit grouping either way. Leave precedence alone. Defer a standard preset until we know what order and omissions it would hide.
3. **Explain the deficit when proved.** The same seven guards mask gaps of seven and one. Show a checked sum of inequalities in the original units when possible. A positive constant in a contradiction can be scaled arbitrarily. It does not by itself measure hours short or the minimum relaxation.
4. M137's cheap eligibility test deserves reuse where work remains duplicated. LU4 already reads numeric inputs directly, including the guarded large-input case. Benchmark against that implementation. Its requested value of 10,000 still fails. Separate reading, term construction and kernel reduction before replacing anything.

**Late report on [#1200](https://github.com/trbarbour/cleap/pull/1200) ([M138](https://github.com/trbarbour/cleap/blob/bdeaed3ccda7a69350adf5ea39335d453b5db687/doc/reports/REPORT-M138.md), reviewed separately from #1199).** Independent extraction reproduces the counts and roughly fourfold speedup. The 32 gains represent 25 distinct requests. Of 221 distinct requests, 37 value equations remain unread. Qualify LU4's large-input claim immediately. Its shortcut works when all inputs are written as numerals. A companion `.succ .nzero` or a nested pair can send a huge input back through recursive counting. I support M138's M115/M137 proposal to prove totality per component and count only where needed. Preserve undefined-input fallback. The later boxes misses also illustrate why an open search must leave confirmation available.

## How far to push the finder

[M135](reports/REPORT-M135.md) · [M135B](reports/REPORT-M135B.md) · [Recorded runs](../scripts/m135b/runs.jsonl) · [Finder](../Cleap/Bridge/NegFind.lean) · [Table display](../Cleap/Bridge/NegShow.lean)

M135's 624 misses in 1,610 eligible requests include 310 table recoveries. Keep fallback. In M135B's deliberately hard 77, the public finder kept all 45 table answers and gained 12. Its 34 direct answers leave 43 misses, with 23 recovered, 14 open and six stopped. I joined the staged and command records by name at 200,000. I count 17 misses costing over 100 ms extra, up to about 2.4 s. A favourable median hides this cost.

| Proposal | Advice |
| --- | --- |
| P2, report both stops | First fix to prepare. Keep the typed first cause even when fallback runs out of resources. Preserve Lean's limit and remedy, propagate interruption and never infer a negative answer. Test all six. |
| P3, read names earlier | Prepare separately. In `Asked.text`, `record` precedes `operandNames`. Also check the earlier `settle?` in `answerText`. Moving one read cannot guarantee the check finishes. Replay `digits:9` and cases where names cost the last available beats. |
| P1, 1,024 bits for both sums | Favour a trial before a default change. The 100 extra answers in M135 measure direct coverage. In M135B the ten extra direct answers include eight table recoveries. Only `digits:14` (open) and `digits:22` (limit) are new potential answers. That projects 59/77 if fallback holds. Run the complete command to establish it. |
| P4, separate heartbeat count | Defer. The usual worst miss used 9,831 of a 50,000 share in the report's units. At 10,000 total, `thick:9` loses a table answer because the pure search runs past its nominal quarter before Lean checks. Treat the quarter as a target. A separate counter alone cannot preempt that computation. |

The 77 have no public inputs and ask for any result. The staged kernel checks and one timed command pass cannot establish general cost or preservation. Include public inputs, requested values, deep misses and small budgets in the next trial.

## Evidence and performance

[M128A](reports/REPORT-M128A.md) · [M139](reports/REPORT-M139.md) · [M139A](reports/REPORT-M139A.md) · [M140](reports/REPORT-M140.md) · [M141](reports/REPORT-M141.md) · [M142](reports/REPORT-M142.md)

- Keep #1140 and #1181. M139's stale reason shows why a stopped check needs independent evidence. M139A preserves all 37 outcomes and proves the 15 recovered reasons. The persistent cost on the 100-line late error was 242–308 ms extra. Retain the check. The two 400-line losses did not repeat. After completed rejection the named line still depends on the reader. Test proof of that line separately. There is still no memory-limit test.
- M140 justifies sufficient guard sets on its accepted derivations. No minimality claim. Extend to multiplier evidence before generalising the display. The kernel checking the rows and witness in LU4 still leaves names and formatting to the presentation code.
- M141 gives no case for tree lookup on the application traces. Measure sparse arithmetic directly, including conversion and kernel memory. Its share of the cost is inferred.
- M142 P1 is a promising experiment for mixed edits. Keep names early and a compact derivation on demand. R2 and R5 missed repeatedly and R4 once. For P2 keep the lazy strengthening-only baseline pending a direct comparison. Try P3 on the 16 lost-name moments. A valid contradiction can survive even if search on its names fails to reconstruct it. Keep that distinction visible.

## Seven fields

[REP109](reports/REPORT-REP109.md) · [REP110](reports/REPORT-REP110.md) · [REP111](reports/REPORT-REP111.md) · [REP112](reports/REPORT-REP112.md)

The fixed-order interval remains **6,398–6,433**. REP109 reduces a hypothetical 1,959-tail cover. REP111 removes the empty surplus case, REP110 the common triple, and REP112 four common fields. With lengths p ≥ q ≥ 4 and intersection c ≤ 3, the union bound p + q − c ≤ 7 leaves just these support sizes.

| p | q | c |
| --- | --- | --- |
| 4 | 4 | 1, 2, 3 |
| 5 | 4 | 2, 3 |
| 5 | 5 | 3 |
| 6 | 4 | 3 |

**A further restriction to prove.** Retain only tails wholly in a set S. For each deletion inside S and demand over the remaining fields of S, every serving tail already lies in S. The same holds for any serving surplus word. Thus if neither surplus support lies inside S, the restriction is tight (empty tail present, no repeats). Every triple qualifies. By [REP61](reports/REPORT-REP61.md) the pair directions therefore give one global linear order.

In that order require the c tight six-field faces **and** the (p − c)(q − c) five-field faces obtained by omitting one field exclusive to each support. For (4,4,1) this adds nine tests to the single six-field face. Join [REP62](reports/REPORT-REP62.md) tables by exact equality on overlaps, without renaming each overlap independently. Compatibility is necessary only. Use REP112 weights on survivors. Its preliminary 43 of 113 exclusions lack a deposited script and checked certificates. Count none yet. Excluding every case would raise the lower bound to 6,399.

## Other proof lines

[REP113](reports/REPORT-REP113.md) · [REP114](reports/REPORT-REP114.md) · [REP115](reports/REPORT-REP115.md) · [REP116](reports/REPORT-REP116.md)

Use REP113's nine tests under its proved conditions. Keep ten elsewhere. Of 1,161 finite environments 244 remain outside, and settling the four-run fork alone would still leave swapped trees. REP114 correctly separates counted values from known failures. Count overlapping failed paths once without enumerating assignments. REP115's branch-local name transport now needs automation with negative tests. REP116 proves transport along injective maps, but inlining loses the call sites that a generated proof would need. Preserve them in a private reader first. Keep generator and library defaults fixed.

[Integration log §3.24](integration/merge-log.md) reports median ready-to-landing time falling from 213 to 53 minutes while landings per hour fell from 15 to 8. The workload changed. Keep bounded batches and one integrator. Separate time waiting for a build from proof and measurement time.
