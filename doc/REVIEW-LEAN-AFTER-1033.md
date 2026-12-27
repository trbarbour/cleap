# Independent Lean review after #1033

27 December 2026 · [Main through #1143](https://github.com/trbarbour/cleap/tree/b19ded70933e805712f383c5b68402905aaaf960) · [Parallel briefs](TASK-LEAN-AFTER-1033.md) · [Handover](HANDOVER-LEAN.md)

## Decision for Tim on the fast finder

**I recommend a separate, opt-in `#logic_neg_find` that tries the bounded descendant of M30 first.** Keep `#logic_neg_show` faithful to the table's actual reply, including open outcomes, selected rules and cuts. Keep `#logic_neg_confirm` and the [M48 permissions](DECISION-M48.md) unchanged. This recommendation needs Tim's approval before a public change.

The weekly client gives a reason to change the order proposed in [M39](reports/REPORT-M39.md). If the old search exhausts Lean's budget first, a better search waiting behind it never gets a turn. By contrast, a programmer inspecting a table needs to see precisely where it stops. For instance the tutorial's restricted table deliberately lacks a rule. The interface must let the programmer observe that fact even if an independent solver can prove the constraints inconsistent.

### What was measured

[LU1](reports/REPORT-LU1.md) measured M30 alone. [LU2](reports/REPORT-LU2.md) measured the command including reading and kernel checking. Its [experiment](../scripts/lu2/Command.lean) calls M113Look.run, proved equal to M92Joint.run by [run_same](../Cleap/Bridge/M113Look.lean). Use that bounded implementation. The original M30 can scan divisors up to a derived coefficient. M39 saw 105 seconds for a case with coefficient 200,000.

| [Recorded results](../scripts/lu2/summary.txt) | Current | Finder first | Quarter budget first, then finder |
| --- | ---: | ---: | ---: |
| Answered, 299 closed request occurrences | 254 | 286 | 286 |
| Sum of request medians | 165.7 s | 42.4 s | 152.1 s |
| 95th percentile | 3,018 ms | 461 ms | 3,070 ms |
| Over 100 ms slower | baseline | 0 | 3 |
| Weekly cases answered across three scales | 58/78 | 78/78 | 78/78 |
| Slowest weekly case | 16.33 s | 398 ms | 7.10 s |

That is about 3.9 times faster overall on this collection. The three capped losses were pinnedOff (+181 ms), part (+112) and round3H (+111). All 200 eligible requests received finder answers. The other 99 used the existing path. **No eligible miss exercised fallback in that set.** The gains were 31 new negatives and one positive. Three common positive answers changed their returned value and 37 changed private witness details. For 102 common negatives the table explanation was replaced. These are material differences even when both proofs are correct.

The [protocol](../scripts/lu2/PROTOCOL.md) used three runs for the repository sample and one per weekly scale, with two processes. The 299 are places in files, not 299 distinct user problems. [summary.py](../scripts/lu2/summary.py) excludes 34 by baseline error status. Retain the actual exceptions and verify why each is excluded in the next run. The checked-in summary gives aggregates. The per-run JSONL is absent. The reported times precede the unnamed-variable display fix.

**Independent check of the weeks.** I used the [26 input vectors](../scripts/lu1/weeks.py) at scales 1, 4 and 60. Reduce any excess coverage to exactly daily need d since all capacity constraints are upper bounds. Ada's day i can then be any integer in [max(0, d − Benᵢ), min(d, Adaᵢ)]. Reject an empty interval. The sum of these integer intervals has no gaps and must intersect [5d − BenWeek, AdaWeek]. This gives the same 18 feasible and eight infeasible weeks at every scale. It independently checks feasibility, without validating the individual printed witnesses. Excluding a whole plan and asking for a different plan remain distinct. The latter includes choices and bypasses this finder.

### Conditions for offering it

1. **Name the claim.** A direct result is evidence about the original query at the supplied input. It confers no table entry and installs no theorem by itself. State explicitly that it can settle a query left open by the table. If retaining reply syntax as the request carrier, make that distinction visible. Preserve requests for all rules, direct evidence, choices and non-total inputs through the existing path. Use [M39 eligibility](../Cleap/Bridge/M39When.lean).
2. **Check the original terms.** [M33First](../Cleap/Bridge/M33First.lean) separates existence of a total result from derivability of one requested value. Keep kernel replay via reaches_yes or Against.no. Never promote a value-dependent exclusion to absence. Strengthen the positive display check so the particular printed value is tied to the replayed witness. LU2 checks existence for an any request and computes the displayed value separately. Keep row positions, binder reversal, unnamed inputs and the value equation auditable. A support is sufficient and may be nonminimal.
3. **Account for the entire request.** LU2 overrides only the table cap to 1,024 bits. [M92](../Cleap/Bridge/M92Joint.lean) retains 128 for round sums and 256 for the final sum. The inherited limits include 1,000 divisors, 2,000 pivots and 60 active facts. These do not bound elapsed time, input reduction or kernel replay. Test M39's large coefficient, 10^30 unused numerals from M103 (eligibility itself checks totality), deep terms and exhausted searches. Reserve time for fallback or expose a typed stop. Never swallow cancellation.
4. **Keep causes separate.** Replace LU2's broad quiet handler and string-prefix classification with typed results. Label fallback and retain its actual reply and cuts. A failed proof check is a diagnostic, never a negative result. Distinguish an unsupported request from invalid evidence or an internal fault. Use a separate elaborator name. Keep the experimental import tree out of the production library until audited.
5. **Show the user the relevant conflict.** Support LU1 proposal 2. Thursday's three constraints explain the absence directly. Trial a parenthesis warning for mixed choice and guards (4). Prototype explicit named presets for rules and run (3) without silently changing permissions. Defer multi-field negative tables (5) until the scheduling client needs to ask about a projected tuple. Introduce the new command in the guide only after adoption and clean-checkout tests.

## Confirmation, arithmetic and reuse

**M107A, M117, M123, M127, M128, M132 and pending M128A.** [#1050](https://github.com/trbarbour/cleap/pull/1050) landed the narrow reader, incorporating M123. Keep it. Defer early multiplier diagnostics until a large real input needs them. Prove the last arithmetic check separately. Preserve typed kernel exceptions and fresh accounting for repeated checks. Where a caller continues after cancellation of a subtask, isolate state and propagate external interruption. M127's elaborator residue is a real retry hazard. It does not allow the kernel to use a false theorem. Keep global atomic behaviour unchanged and prepare a minimal upstream reproducer for Tim to consider.

[PR #1140](https://github.com/trbarbour/cleap/pull/1140) was open with [green CI](https://github.com/trbarbour/cleap/actions/runs/52106940445). Tim approved the stopped-check message. I also recommend approval of the **additional** message when the kernel rejected evidence but the reason could not be read. Three of 53 requests took this route. In [runConfirm](https://github.com/trbarbour/cleap/blob/1f15ac28f8c2d1d221a7cbca38b5b127274da946/Cleap/Bridge/M19Confirm.lean), a stopped check with a readable reason still prints refusal based on Meta reduction. For this branch I prefer M132's recovered policy. Independently check the refusal equation or keep the verdict undecided. This is a further change. Preserve the original check and theorem installation on success. [M128A](https://github.com/trbarbour/cleap/blob/1f15ac28f8c2d1d221a7cbca38b5b127274da946/doc/reports/REPORT-M128A.md) missed the timing threshold on valid 400-line evidence (3.85 to 4.08 s). Three repeats did not reproduce it. Record the miss and the repeats together.

**M110 and M113.** A reachable pivot can require 2d+1 bits. A check after the pivot suffices only for a stored-size promise. Use the proved round bound with strict per-operation fallback. A table limit alone cannot be advertised as the maximum size of all intermediates.

**M118, M124, M130 and M133.** Equivalent guards can guide a bounded search to different points. If normalising, retry the originals with the remaining shared allowance. Reserving half at twelve steps displaced 527 answers for two recoveries. The shared retry recovered 23 of 24 known losses at 1,000 divisors but cost 22% on new requests. Keep it outside LU2 for now. A true seed can displace a needed fact. Retain eviction controls. Prefer M133's novelty check before archive allocation if adopting M51, retaining the first-run twos percentile miss (1.07 against 1.05).

**M114 and M125.** Keep a compact checked derivation when evidence is repeatedly required. For changing guards and yes/no queries, extract M53 support immediately and discard the large outcome. M125's direct comparison supersedes the earlier preference for a fresh run on those streams. For monotone strengthening, skip extraction until requested. Continue comparing coverage and memory against fresh M53.

**M120–122 and M126.** Status evaluation dominates reading. Avoid more projection rewrites. Use M121's bakery and exam evidence for long-chain tests before adopting tree lookup. For supplied evidence check the original first, eliminate zero multipliers, compact, then collect support. A wrong unused line must still fail. Transport positions through repeated guards and both rows of equations. Removing all guards can expose a private binder and renumber unknowns.

**M129 and M131.** M131 confirmed 208 original proofs, six mixed inputs and two tests. Hold the mixed path. Prefer the small all-numeral pair extension when there is actual demand. M131's round3H, nested, round3 and priced losses were 344, 190, 189 and 169 ms respectively. Noise controls matter but no M103 waiver transfers.

## Representation and counting

**REP89, REP90, REP93–95 and REP100.** Seven-field fixed orders now lie in **6,398–6,433**. REP89 discharges completeness. I decoded [REP90Best](../Cleap/Tests/REP90Best.lean) into 1,994 tails including the empty one. Each deletion yields all 1,957 injective words on the six remaining fields. This checks 13,699 requirements. The next lower-bound question is whether 1,959 tails suffice.

Here is a proposed reduction. Use REP89 to remove the removable case of REP100. For two absent nonempty extras p,q, REP93 gives lengths at least three and REP94 bounds their common support by four. **If p has length three, q must have the same support.** Otherwise remove a letter of q outside p by keeping only whole tails avoiding that letter. REP84 gives a six-field one-extra face with p still absent and the empty tail present. REP95 excludes this. Thus q is contained in p and has length at least three. Check all interface premises in Lean. The case of an empty extra is separate.

**REP98, REP99, REP102 and REP103.** For a known four-field environment use 54 as the general upper bound. REP98's eight versus nine concerns selected pieces. Keep 17–57 for unknown environments with adaptive tree observations. Use disjoint label ranges across suppliers. Nine two-field tests now also cover the once and even conditions. Keep ten where equal-valued runs leave different continuation counts outside the proved cases.

**REP97, REP101 and REP104–108.** Transport names and worlds together. The common fragment moves equality labels but cannot yet move a branch-local unknown. REP106's call names require an explicit path map. Use total mass less the opposite lower count for a source upper bound. REP105 rules out deciding source exactness from the zero-fuel observation alone. REP107 adds useful independent evidence of permanent failure. Avoid double counting overlapping failures. At positive fuel in REP108's generated fragment, exact and justified coincide under the common text, reader and world conditions. Preserve those conditions before extending to calls.

## Evidence and status

[Integration §3.23](integration/merge-log.md) records 125 changes in 8 hours 16 minutes and median wait of 213 minutes. Keep bounded batches and check message expectations on both main and waiting branches. #1050 showed a name check alone misses those collisions.

The following reports were on the pinned main. I inspected reports and selected implementations, checked aggregate arithmetic and performed the two finite checks above. I did not run Lean or reproduce the timing runs.

[LU1](reports/REPORT-LU1.md) · [LU2](reports/REPORT-LU2.md) · [M107](reports/REPORT-M107.md) · [M110](reports/REPORT-M110.md) · [M113](reports/REPORT-M113.md) · [M114](reports/REPORT-M114.md) · [M117](reports/REPORT-M117.md) · [M118](reports/REPORT-M118.md) · [M120](reports/REPORT-M120.md) · [M121](reports/REPORT-M121.md) · [M122](reports/REPORT-M122.md) · [M124](reports/REPORT-M124.md) · [M125](reports/REPORT-M125.md) · [M126](reports/REPORT-M126.md) · [M127](reports/REPORT-M127.md) · [M128](reports/REPORT-M128.md) · [M129](reports/REPORT-M129.md) · [M130](reports/REPORT-M130.md) · [M131](reports/REPORT-M131.md) · [M132](reports/REPORT-M132.md) · [M133](reports/REPORT-M133.md) · [REP89](reports/REPORT-REP89.md) · [REP90](reports/REPORT-REP90.md) · [REP93](reports/REPORT-REP93.md) · [REP94](reports/REPORT-REP94.md) · [REP95](reports/REPORT-REP95.md) · [REP97](reports/REPORT-REP97.md) · [REP98](reports/REPORT-REP98.md) · [REP99](reports/REPORT-REP99.md) · [REP100](reports/REPORT-REP100.md) · [REP101](reports/REPORT-REP101.md) · [REP102](reports/REPORT-REP102.md) · [REP103](reports/REPORT-REP103.md) · [REP104](reports/REPORT-REP104.md) · [REP105](reports/REPORT-REP105.md) · [REP106](reports/REPORT-REP106.md) · [REP107](reports/REPORT-REP107.md) · [REP108](reports/REPORT-REP108.md)
