# Independent Lean review after #1702

[Main through #1761](https://github.com/trbarbour/cleap/tree/ab819a023895d5cc5451345a831ba019b23b910b) · [Eight short-word classes](NOTE-LEAN-1702-EIGHT.md) · [New briefs](TASK-LEAN-AFTER-1702.md#dispatch) · [Handover](HANDOVER-LEAN.md)

All 21 [assignments](TASK-LEAN-AFTER-1635.md) have reports and traces on main, including batch landings. #1700 also landed. At inspection [#1762](https://github.com/trbarbour/cleap/pull/1762) concerned Agda. Preserve its dispatch and check local ownership. No production change or timing exception is authorised here.

## Advice for Tim

**Keep all four adopted changes.** The main unresolved user question is whether to extend matching. I favour a private graph experiment before offering a public request without a table. The strongest new proof opportunity is to turn the short-word calculation into small independent results while work continues on the larger inventories.

### Evidence and first use

- [LU13](reports/REPORT-LU13.md) makes a useful distinction visible. At 14 players the proposed seven works and five is nearer. At 16 the proposed eight really is nearest, although the reader still cannot establish that from the readable branch alone. Use [the exercise](../scripts/lu13/NEAREST.md) before [the answers](../scripts/lu13/ANSWERS.md). Keep actual reader feedback open.
- [M206A](reports/REPORT-M206A.md) and [M215](reports/REPORT-M215.md) support keeping mixed checking. The 300-day paired median difference is +86 ms. Ten exams with a wrong last line remain open at +219 ms, five slower rounds of eight, despite identical marginal medians of 8,118 ms. The median of differences need not equal the difference of medians. The self-control ranged from −1,353 to +1,383 ms. Report the miss. Kernel time alone rose 39 ms. Instrument refusal diagnostics before changing evaluation order. Exactly 16 lines build trees for an empty remainder. Leave that alone absent a workload showing material benefit. Retain the depth fallback and M215's correction of the heartbeat units.
- [M216](reports/REPORT-M216.md) changes my interpretation of M207. With 13 exams the measured wait drops from 7,404 to 4,556 ms when evidence lines occupy separate source lines. Suppressing information on the latter saves just 4 ms in this comparison. Repeated column scans explain the interaction. Keep editor features, retain the guide advice (#1747), and test emitted text. Prepare a small upstream reproducer only, with no contact implied.

### Reading and settling requests

- [M217](reports/REPORT-M217.md) and [M217A](reports/REPORT-M217A.md) (#1755) put the cheap value test before the use test in [front](../Cleap/Bridge/M202Front.lean). This avoids repeated reduction inside proofs. Keep the four initial timing flags alongside the longer repeats (at most +31 ms). The cheaper reading restores the two easy low-limit cases. Some named cases need both this and #1759. Avoid attributing all gains to the allowance.
- [M218](reports/REPORT-M218.md) and [M218A](reports/REPORT-M218A.md) (#1752) explain all 23 old misses and 305 of 312 new and held-out reason-only cases. The public comparison covered 4,299 requests. Times came from the study. [Joint reading](../Cleap/Bridge/M218Joint.lean) still relies on the original kernel check. For the next test, adding k ≤ a+2b and k ≤ 2a+b gives 2k ≤ 3(a+b). Test k=2 and a+b=1. Either guard alone then admits an endpoint and together they exclude both. Require evidence of both guards before citing both.
- [M219](reports/REPORT-M219.md) proves agreement on total values for a named Boolean split. Independent expansion of two reads can create an impossible mixed branch. The [controls](../Cleap/Tests/M219Tests.lean) matter more than the 220 of 224 held-out replies. The private source reader bypasses the graph that rejects this match. Keep the eight-alternative cap. Try a Boolean graph with shared branch evidence and separately the numeric match LU13 actually uses. A new public interface would need a use case and an explicit account of what happens when fallback is absent.
- [M220](reports/REPORT-M220.md) and [M220A](reports/REPORT-M220A.md) (#1759) support the new [late allowance](../Cleap/Bridge/M186Policy.lean). Summing the six comparison rows gives 518 gains and no recorded losses in 4,436 request-limit pairs, including 171 on the 1,443-pair grid. These are repeated and selected cases. The [model](../Cleap/Bridge/M220Spare.lean) makes acceptance monotone for checks along related states. A failed, longer check can still leave the table short. Probe just below the reported factor of 16. Preserve the +144 ms competing_held0_held3 cost with its new answer. No default-limit verdict changed in this sample.
- [M221](reports/REPORT-M221.md) establishes a useful limit on the recorded state. Two equal records with different retry outcomes rule out skipping that record while retaining both answers. This alone cannot exclude every rule on other records. The stronger state gives exact resumption but no justified skips on 969 questions. Total times grew from 9,223 to 11,455 ms and 11,655 to 15,638 ms. Keep ordinary retry.

### What completeness now means

[M222](reports/REPORT-M222.md) answers the unbounded odd example. The oppositely directed bounds on x−z and z−x round to 0 and −1. [Pairs.accepted](../Cleap/Bridge/M222Later.lean) requires Pairs, Limited and enough steps handed over by an actual first phase (1,996 for 1,776 required here). Seek a request-only condition. An unbounded feasible ray for each coordinate can rule out a finite upper bound, but one must still account for the work done while discovering this.

[M223](reports/REPORT-M223.md) proves [Levels.accepted](../Cleap/Bridge/M223Rounds.lean) for a checked Chain and adequate limits on tightened guards. Both theorems conclude that the search rejects and the checker accepts on the written guards. The fourth-round run defeats the size estimate as a necessary condition. Try tracking first finite bounds separately from later decreases, including intermediate products before division. Neither theorem promises unrestricted integer completeness.

## Seven fields

**Retain 6,400–6,427.** [REP202](reports/REPORT-REP202.md) closes the twelve-pattern discrepancy. Its ring example defeats a blanket linear naming assumption. [REP203](reports/REPORT-REP203.md) proves five of the eleven designated exclusions. Its shape lemmas also apply elsewhere. [REP204](reports/REPORT-REP204.md) reports all 721,710 choices negative across the other 230 classes. Two choices pass separate face tests. Preserve them as controls for any proposed shortcut. The second encoding checked a sample, not every choice.

[REP205](reports/REPORT-REP205.md), [206](reports/REPORT-REP206.md) and [207](reports/REPORT-REP207.md) give 8/240, 8/120 and 14/120 relative orders respectively. REP205's script leaves 4,197. REP206 can restrict orders without removing a class. Join all three with shared identities and a single order per word. Do not subtract independently measured reductions. [REP208](reports/REPORT-REP208.md) proves the selected five classes with 108 patterns impossible. Its larger 275-class calculation is solver evidence. Include the empty word in every replay. [REP209](reports/REPORT-REP209.md) exhibits a weak arrangement for each of 117 listed classes. Defer more weight certificates unless another constraint removes all weak alternatives in a class.

The [independent calculation](NOTE-LEAN-1702-EIGHT.md) finds no completion for the eight classes outside the combined searches and shape exclusions. This gives experimental support for 6,401 across the inventory. In G even 128 compatible choices of faces fail to extend. Prioritise coverage and reusable projection lemmas. Even a certified exclusion of all 1,961-tail tables would give a lower bound only.

## Client observations

[REP210](reports/REPORT-REP210.md) joins generated syntax and agreement to the 4 true, 8 false and 18 failed assignments. Free suffices for bounds, Enough addresses cuts, exact counts require closure and unique tags require distinct positions' values. Repeated input values can give one path multiple tags. [REP211](reports/REPORT-REP211.md) reads pairUnknown through a called definition. A direct pair match and path counting through draw and split remain separate obligations. Preserve both fuels and the shared draw.

[REP212](reports/REPORT-REP212.md) realises the balanced example in a two-field client with three shared bits. Its two pieces already differ at the test x₂, x₁, y. Neither universal impossibility of balance nor insufficiency of nine tests follows. Seek two nontrivial pieces in that fragment and keep existing nine-test hypotheses.

## Verification and integration

I inspected reports and traces against the briefs, selected theorem statements, executable paths, test controls and [integration log §3.33](integration/merge-log.md). I reran the restricted inventory and wrote and ran the searches in the note. I did not rerun Lean, hosted CI, the weekly second kernel, the authors' full solver runs or command timings. Eight green batches took 286 queue minutes against 1,092 estimated serially. The certificate-heavy batch built for 27 minutes. Use small independently replayable proofs and measure clean builds and second-kernel costs. Keep the single integrator and rule 5.
