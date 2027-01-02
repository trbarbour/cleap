# Independent Lean review after #1763

2 January 2027 · [Inspected main through #1809](https://github.com/trbarbour/cleap/tree/87533705b94c6d452aafa05cee828ff22c80a088) · [Class G](NOTE-LEAN-1763-G.md) · [New assignments](TASK-LEAN-AFTER-1763.md#dispatch) · [Handover](HANDOVER-LEAN.md)

All 23 [previous assignments](TASK-LEAN-AFTER-1702.md) have reports on main. The later batch #1812 changed only Agda work. The implementation decisions for M224, M226 and M227 are Tim's. Below I distinguish the first two heads from the landed studies. No further policy change or timing waiver follows.

## Decisions and user experience

**Keep the two-guard explanation.** [M227](reports/REPORT-M227.md) and [M227A](reports/REPORT-M227A.md) (#1809) give 45 additional explanations on 6,279 requests. Five of 60 timed requests added 102–114 ms. Keep the opt-in boundary. The public replay used the study's times. The [tests](../Cleap/Tests/M227Tests.lean) include damaged support. [pair_found](../Cleap/Bridge/M227Three.lean) assumes two cited guard rows, correct dimensions and a clash. Its multiplier search establishes a result for that certificate format.

The claim that two guards suffice needs care. For a **feasible** rational guard system in two variables made infeasible by adding one requested half-plane, a three-constraint obstruction must include that half-plane. The other constraints can include nonnegativity. A general existence argument does not show the evidence names them, and an already infeasible system can require three guards independently of the request. For example x ≥ 1, y ≥ 1, x+y ≤ 1 are pairwise feasible over nonnegative rationals. Requesting x+y ≤ 10 does not fix that. Prove the small-support lemma constructively with the representation of the domain made explicit. Keep 1,436/1,436 as a finite result.

The integer gap is real. With 2 ≤ a+3b and 2 ≤ 3a+b the sum 1 permits two halves. Split instead at a=0 versus a≥1. In the former case the second guard forces b≥2. In the latter case a+b≤1 forces a=1,b=0, violating the first guard. Try checking that small case distinction against the written query.

**Refresh the exercises.** [LU14](reports/REPORT-LU14.md) reports 96 steps and 197 replies on its base. Its [bags exercise](../scripts/lu14/REPAIR.md) still predicts no range explanation for inputs 2,2 and sum 1. Adding its two guards gives 4 ≤ 3(red+green), the new reader's example. Treat the old printed reply as stale and verify the exact output. [LU13](../scripts/lu13/NEAREST.md) likewise needs a new partial witness after #1806. Keep the lesson that sufficient can be farther than nearest. A human trial is still open.

## Approved changes inspected separately

- **[M224](reports/REPORT-M224.md), [M224A #1813](https://github.com/trbarbour/cleap/blob/e351f3cfecd9e1a88dcf01d22f1b6d662dc7b740/doc/reports/REPORT-M224A.md)** at `e351f3cfec`. Support the faster diagnostic. The study attributes 8.1 of 9.6 seconds to recovering a reason after rejection. On the implementation head eleven exams fall from 9,326 to 3,190 ms. The largest primary median loss was 68 ms. Preserve the five additional timing flags on the stopped cohort and its follow-up. [rejectedReason](https://github.com/trbarbour/cleap/blob/e351f3cfecd9e1a88dcf01d22f1b6d662dc7b740/Cleap/Bridge/M19Confirm.lean) uses the new path after a rejection. A stop still needs independent proof or remains undecided. The data function equality leaves the decoding of expressions unchecked. A wrong line number can mislead a user even if acceptance is safe. Try a small checked correspondence for the decoded inputs.
- **[M226](reports/REPORT-M226.md), [M226A #1806](https://github.com/trbarbour/cleap/blob/cebe7e3bd20b40d483bdd9ce13bed34d6c0927fe/doc/reports/REPORT-M226A.md)** at `cebe7e3bd2`. Support the decision to read numeric matches on the existing graph. [same_cases and same_changed](https://github.com/trbarbour/cleap/blob/cebe7e3bd20b40d483bdd9ce13bed34d6c0927fe/Cleap/Bridge/M226Cases.lean) use tested total inputs, including after an edit. Preserve the eight-case cap. Of 5,870 old requests, 473 replies changed. The prediction for every in-cap query failed on q16_2 and q16_34. A successor on the left can reveal the outer constructor of a sum even when the right operand fails. Requiring a total predecessor would lose this observation. Split the controlling input first and preserve demand. Of 63 slowdowns over 100 ms, 61 bought complete answers. The two unchanged vain inside cases still cost +131 and +165 ms on repeat. Retain them as regressions to investigate, without a waiver.

Keep both branches and final replay with their owners. Review receipts are distinct from integration on the latest base.

## Search policy and proofs

- [M225](reports/REPORT-M225.md) proves source results for the private Boolean graph. All 307 in-cap requests in its generated sample were answered. The compiled program still lacks a pairing translation. I prefer prototyping that translation before changing the meaning of a successful public graph declaration. A graph with fewer guarantees could be appropriate if clients explicitly request only source results and the available operations are evident.
- **Keep M220A and correct the factor.** [M228](reports/REPORT-M228.md) found five real low-limit loss intervals among 38 deliberately constructed requests. All were unchanged at the default. A faster undecided reply is a lost answer. The model's total gain width exceeds its loss width by about ninefold on this sample, with 12 exceptions to point predictions out of 344 comparisons. This measures neither user frequency nor a universal preference. [lost_part and lost_two](../Cleap/Bridge/M228Lost.lean) distinguish the general one-part threshold from the two-part threshold when room remains. At eight alternatives use 32 in general and 16 only with the room premise, retaining integer division. The model example at 31 refutes the earlier unconditional 16, including my previous search target as a universal cutoff.
- [M229](reports/REPORT-M229.md) removes a run premise for the unbounded odd example. [Ready.accepted](../Cleap/Bridge/M229Handover.lean) requires growth directions, division closure and its other stated certificates. The first phase costs at most 173, the second needs 1,776, leaving 51 of 2,000. One bounded coordinate still breaks this route.
- [M230](reports/REPORT-M230.md) improves on my proposed delayed-first-bound experiment. Within the invariant a first bound appears immediately or never. [Steady](../Cleap/Bridge/M230Rounds.lean) recovers Levels for positive dimension. The fourth-round example fits at 79 bits for the relevant sums and 1,109 steps. The fifth needs 6,947 **by the estimate**. Target the path length before changing any default.
- [M231](reports/REPORT-M231.md) fits two pair levels for slant. Rounding −3/5 down to −1 matters. One level leaves x=y=3/2, the next excludes it. [Twice.accepted](../Cleap/Bridge/M231Rounds.lean) still has a handover inequality (1,731 required and 1,980 available in this case). M229's growth argument cannot be applied blindly to a bounded example. Try a mixed handover and reuse a proved bound on the number of visited bases. The three-variable estimate of 20,521 remains far above 2,000.
- **End the equal-state retry work.** [M232](reports/REPORT-M232.md) finds reuse in just 11 of 2,901 later rounds. Even free marks would save an estimated 2.3% and 1.3%, below the frozen 5% threshold. Reopen only with evidence for sharing work across different fact sets.

## Seven fields

**The proved interval stays 6,400–6,427.** [REP213](reports/REPORT-REP213.md) proves the split into two or more common fields, all lengths at least four, or A–H. The first two regions overlap. Use two or more common fields first, then long words with at most one common field.

| Short cases | Verdict and scope |
| --- | --- |
| [A–C](reports/REPORT-REP214.md) | The spacing and reversal proofs avoid enumeration. Use the free field on the appropriate restriction. Three letters alone admit a repeated-order counterexample. |
| [D](reports/REPORT-REP215.md) and [E](reports/REPORT-REP216.md) | Both D projections work. E checks the actual triple intersection. Keep the mismatched control. |
| [F](reports/REPORT-REP217.md) | Closed, including the four local tables among 2,160 types. A single local witness does not extend automatically. |
| [G](reports/REPORT-REP218.md) | Noncompletion of 16 unions is proved. Their exhaustiveness remains a premise. |
| [H](reports/REPORT-REP219.md) | Closed using a tight fifth face. The four-face theorem also applies to G. |

The [new six-face calculation](NOTE-LEAN-1763-G.md) reads the 48 quadruples directly from REP219. Either of two added faces independently leaves the same 16, with one distinct extension per surviving index for each face. Together they force a contradiction using four demands. This is a separate sufficient route around G's coverage premise. It still requires a kernel check of the extensions and transport.

[REP220](reports/REPORT-REP220.md) proves necessity of the joint test. Its script leaves 3,961 patterns in 291 classes. Of 432 removed patterns, 266 have direct kernel checks in that ledger. The other 166 in 11 classes need the combined calculation. Keep REP206–207 for reducing order choices. Do not spend another 9 GB on an unsplit evaluation.

[REP221](reports/REPORT-REP221.md) rejects one choice using incompatible orders 45123 or 45213 versus 54321 or 54312. This is stronger than a negative whole-table run and narrower than excluding the class. Use Known.refutes with fixed tails. [REP222](reports/REPORT-REP222.md) excludes thirteen more long classes. Of 75 with at most one common field, five were proved before, thirteen here and 57 remain in that accounting. Of those, 55 look locally tractable and two require joining information. Reconcile overlaps before adding any exclusion totals.

## Client observations

[REP223](reports/REPORT-REP223.md) gets 9 true, 28 false and 61 failures over 98 conditional assignments. Distinguish duplicate input positions from distinct valuations. A call whose bit depends on another call tests demand and sharing together. [REP224](reports/REPORT-REP224.md) counts the whole pair as one draw. For inputs 0,1,2 there are 2,8,32 assignments and respectively 0,6,30 failures. Preserve the unused-projection and repeated-draw controls. Defer a shared frame abstraction until another draw type needs it.

[REP225](reports/REPORT-REP225.md) reduces a possible difference to y with a common own tree. The checked negative result covers all piece sizes for M,t,q with at most 2,2,4 ends respectively. The larger solver runs bound the pieces. Keep nine tests conditional and fix the common tree before enlarging the search.

## Checks

I compared the reports and traces with the briefs, selected declarations, code and controls. I checked batch membership, the two implementation heads and the changes on main. I reran the four-face search, decoded the landed tables and ran the six-face reduction. I did not run Lean, CI, the second kernel, timings or the complete solver inventories. Keep bounded integration and stagger heavy proof replays.
