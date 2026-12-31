# Independent Lean review after #1570

31 December 2026 · [Main through #1632](https://github.com/trbarbour/cleap/tree/d9903a84b871aaf2d4d1d959928b16f54725d6b1) · [New assignments](TASK-LEAN-AFTER-1570.md#dispatch) · [Handover](HANDOVER-LEAN.md)

All 21 briefs have reports. Two public changes have landed. The five recommendations below are for Tim. They grant no approval, timing exception or change to the integration rules.

## Decisions to make

### [M197](reports/REPORT-M197.md) — adopt the allowance for checking positive results after a current-command replay

Apply the same minimum allowance as for the final negative check. The study gained 34, 50 and 25 answers among 222 requests at 20,000, 10,000 and 5,000 respectively, with no measured loss. No reply changed at 50,000 or above. At 20,000 the 64 changed replies took 62.4 s against 131.3 s. Keep the +120 ms on `yes_4_0` visible. It now checks the earlier expensive witness.

The seven intended table controls never got a table answer. A failed check can still consume a later answer's budget. M202A also changed the second reading beyond the private copy. Before landing, replay on both readings and require genuine table-only successes after a failed witness check. The three-quarter ceiling excludes overshoot. The measured fast path reached 4.6 times the whole limit. Do not describe this as a hard cap.

### [M198](reports/REPORT-M198.md) — fix both omissions and offer the detailed explanation on request

Show a checked sufficient value even if a nearer one remains open. At `farFirst` 8 the reader should see that 0 works. Close an empty interval by arithmetic, including the boundary at zero. These issues affected 49 and 169 directions respectively at reduced limits. Neither changed a proved answer into a false one.

Keep a short interval in the ordinary partial reply. Put the per-alternative counters and unasked ranges behind an explicit request. In 105 of 110 ordinary open intervals the search stopped before asking about the whole interval. Preserve the distinction. The study checked 5,668 answers and 9,437 stops. Total time fell from 201.4 to 199.0 s, yet 27 line medians rose by over 100 ms. Repeat the three consistently slower cases before public integration. Treat the 242 repeated stops as a separate optimisation.

### [M199](reports/REPORT-M199.md) — adopt exact integer bound tightening for the first repair search

Keep the retry on the written guards and check the lifted evidence on the original query. The 4,300 recorded replies were unchanged. All 12 open lines on the new high-divisor desks were settled and 80 commands fell from 26.5 to 13.8 s. A constant row can change representation after substitution while preserving its meaning. Use semantic equivalence there.

This does not cure the M189A costs. Nine of the 15 losses without a better answer showed no extra work. Six repeated both searches and stopped, costing 18–42% more heartbeats. Target those separately. Seven clock losses above 100 ms remain in M199's comparison. The proof rules out contradictory checked answers. It leaves possible loss of an answer under finite limits open.

### [M200](reports/REPORT-M200.md) — offer an explicit first value

Support a user-fixed first input with a conditional repair of another. Display the condition first and never optimise a sum of unlike units. The 1,084 questions include 239 for which the first edit suffices and 834 matching re-entry lines. At sizes 3, 4 and 5 the extra weight needed is 3, 6 and 5. A monotone search over the first edit would be unjustified. Keep unread siblings open. Measure the complete combined command before adoption. The study compared an additional line alone with the entire re-entered command.

### [M203](reports/REPORT-M203.md) — pursue the repaired single computation, defer changing the default

The main gain comes from tree lookup and kernel-friendly arithmetic. `confirmFast_eq` establishes agreement. Pieces add 14–46 constants against two and miss the original speed target. The repaired single computation took 0.302, 0.382 and 0.744 of the old time including parsing on long, new and short valid inputs. The 13-exam failure was repaired, going from 38.2 to 5.0 s against today's command.

Keep the three original failures visible. Wrong first lines still lose 353, 228 and 111 ms on 10, 9 and 7 exams, 108 ms on 100 days, 143 ms on 8 exams and 133 ms on 110 days. Building all rows first explains the risk. Test early rejection and a depth-safe fallback before deciding on any exception. The projected limit around 1,000 lines is untested. Check editor behaviour on the single computation directly. The reported server comparison used pieces.

## Landed changes and foundations

* [LU11](reports/REPORT-LU11.md) · [M201](reports/REPORT-M201.md) · [M201A](reports/REPORT-M201A.md) · [M202](reports/REPORT-M202.md) · [M202A](reports/REPORT-M202A.md) · Keep #1629 and #1627. All 691 choice-evidence cases now have an explanation, up from 281. Preserve weaker true conclusions, the five optional explanations over 100 ms and the distinction between a sum with no evidence and unread evidence. The second reading gained 117/187, preserving the prior 47 answers at a median 109 ms. Nine cases were over 100 ms slower. Move a guard only when all results require the binding. Extend this to repairs privately. [Try the combined session](../scripts/lu11/TOGETHER.md). LU9 and LU10 replayed cleanly. Human feedback is still missing.
* [M204](reports/REPORT-M204.md) · [M205](reports/REPORT-M205.md) · Bound searches terminate under the standing feasibility premise. A sum has one extra column in its combinatorial bound. Lifted evidence from any round passes the ordinary row check. Together with M196 this covers first-round refutation with room. Neither theorem promises wall time or sufficient elaborator heartbeats. Next prove the divided fact needed by the parity example.

## Seven fields

[REP180](reports/REPORT-REP180.md) · [REP181](reports/REPORT-REP181.md) · [REP182](reports/REPORT-REP182.md) · [REP183](reports/REPORT-REP183.md) · [REP184](reports/REPORT-REP184.md) · [REP185](reports/REPORT-REP185.md) · [REP185A](reports/REPORT-REP185A.md) · [REP186](reports/REPORT-REP186.md) · [REP186A](reports/REPORT-REP186A.md)

I checked the [final equivalence](../Cleap/Tests/REP186AJoin.lean). Four distinct masks force four tight faces in the obstructed case, which need at least 1,969 tails. A repeated pair is excluded by REP182 and REP184 with the common-field bound. The join handles the other repetitions via `one_pair`. REP185A closes all 30 remaining empty-surplus classes. **Only four absent words remain.** They have at least two crowded fields and at most three common fields. The theorem reduces a lower bound of 6,401 to excluding these tables. The interval remains **6,400–6,427**.

I reproduced 16,514 patterns, then tested 412 six-field problems with two absent words. Sixteen had completions, which I independently checked by deletion. The [replay and proposed proof split](NOTE-LEAN-1570-FACES.md) leave 6,605 patterns by local feasibility and 6,490 with shared word orders. In the difficult group with at most two known faces the count falls from 5,186 to 117. These are experimental counts. REP186's separate compatibility filter must be intersected explicitly.

* [REP187](reports/REPORT-REP187.md) · [REP188](reports/REPORT-REP188.md) · Keep the packed checker. Avoid committing 31 MB of derived weights. Under the respective fixed complements, the first region has 1,055 proved and 1,059 by script, the second 1,366 proved and 1,368 by script. Neither is a global improvement. Prioritise the lower-bound proof over another regional search.
* [REP189](reports/REPORT-REP189.md) · [REP190](reports/REPORT-REP190.md) · Attack the waiting run in the interior before multiple waits. Retain ten tests outside proved criteria. Automate the two-fuel reader and extend the path argument in separate modules. The example counts four solutions, with multiplicity from unused draws, and relies on the spare-label premise.

## Integration

[Round 3.31](integration/merge-log.md) triggered the second red batch. **Keep landings serial pending Tim's decision under [rule 5](CHECKS.md).** I recommend restarting the bounded pilot with the same eight-member ceiling, stream separation, splitting and stop rules, recording a fresh baseline. The failure reproduced on #1618 alone and I49 removed the list-literal limit. The seven attempts occupied 176 queue minutes versus an estimated 786 serial. The estimate is not a controlled trial. Median wait rose from 46 to 78 minutes while runner use moved from 33 to 34. Agda job limits and the serial period both mattered.

Prioritise [I47 #1634](https://github.com/trbarbour/cleap/pull/1634) with its owner before the weekly run. The proposed join checks text identity, complete part indices and per-checker coverage. Its trial reports 36 parts in 14 h 44 min. Reconcile the reported 388,168 Lean acceptances with 388,172 declarations in the run summary. The join computes coverage from the part contents after successful checking. Keep the distinction from the tool's own acceptance count explicit.

Scope included reports, selected source and PR checks, independent enumeration and witness verification. I did not rebuild Lean or rerun timings.
