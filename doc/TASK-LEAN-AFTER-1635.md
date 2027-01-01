# Lean assignments after #1635

[Review](REVIEW-LEAN-AFTER-1635.md) · [Handover](HANDOVER-LEAN.md)

## Dispatch

**21 independent starts** at [#1699](https://github.com/trbarbour/cleap/tree/ee6f58ca95016c5ff6ebb078d4919f7ee78657e3). Reserve LU13 for usability. Prioritise M215, M217, M218, REP202–205 and REP210. Claude checks local owners and pending branches, schedules and integrates. Keep #1700 and any integrated reruns with its owner. No branch below requires its result or a sibling branch.

## Delivery

Use [STREAMS](STREAMS.md#delivery-for-each-lean-assignment) and [CHECKS](CHECKS.md) including rule 5. Separate owner, branch, worktree, builds and writable outputs for each ID S. Own new Cleap/Bridge/S*.lean, Cleap/Tests/S*.lean, scripts/s/ (lowercase ID), doc/reports/REPORT-S.md, doc/trace/S.md and per-module registrations and pins. Keep private patches there for disposable copies. Leave shared commands, proofs, CI, generators, guides, defaults and policies untouched. Coordinate additive registrations. Stagger costly builds and use small replayable certificates with measured peak memory and second-kernel costs.

Lean 4.36.0, L13 and D29. No choice, holes, native proof substitutes or audit exceptions. Pin dependencies, at most propext and Quot.sound for correctness, respecting stricter limits. Give an importing example, adverse controls, reproduction commands and first unmet obligation. Explicitly state local premises. A checked counterexample or sharply isolated gap is useful. Identify what is proved, evaluated or estimated.

For experiments freeze inputs, held-out cases, hypotheses, budgets and success criteria before runs. Use exclusive timing slots, paired alternating order and self-controls. Retain per-case records, stops, failures, medians, tails, work and every loss over 100 ms, including first runs. No new waiver. Compare complete replies and proofs on original requests. Keep cancellation, refusal and resource exhaustion distinct.

## First use and commands

### LU13 — Predict and check a repair

Extend LU12 privately with one exercise where an unread alternative leaves a nearer value open. Ask the reader to predict sufficient versus nearest, re-enter the witness and check a closer input independently. Include a fully readable control and an answer key. Replay from a clean environment with elapsed setup and session times. Separate rehearsals from human feedback.

### M215 — Check the mixed boundary

On #1699 compare M206 mixed, current M203A and a current self-control. Include the four M206 misses, 300 days, lines 15–17, references across the switch, a malformed reference and the 1,021/1,022-row depth pair. Freeze eight paired rounds for the disputed timings before starting. Report depth fallback, heartbeats and repeatability. Share records with #1700's owner, who alone tests the adoption branch.

### M216 — Where editor time goes

Reproduce M207's 13 exams, then vary density independently of length. Instrument elaboration, information trees and kernel work in a disposable copy. Try deferring one repeated hover computation. Compare hover text, spans, uses, go-to-definition, edits, invalidation and cancellation. Reject speedups that lose information or move all cost to the first hover.

### M217 — Eight costly replies

Find the seven unchanged plain requests and outside value 1 1 in M211. Replay M211A with and without the second reading in a private copy. Separate rereading, expansion, proof checking and table time. Try a structural unsupported-case test. Require the 840 complete lines, all fallback witnesses and identical refusal behaviour on the original cohort plus unseen nested names. Report any skipped useful attempt.

### M218 — Explain the joint lower bound

Classify all 23 unexplained M214 sums. Use only evidence actually present. Prove a reader sound for a whole-sum guard, including repeated variables and positive scaling. Test a+b ≥ 3 at 2 and 3, swapped arguments, a wrong coefficient, a strict inequality and a guard local to one branch. Report coverage and added explanation time. Withhold any global claim unsupported by the evidence.

### M219 — One match with sharing

Try a Boolean match on a named unknown in one M211A alternative. Prove both directions of value derivability with the same environment and recheck the changed input on the source. Exercise a repeated scrutinee, unused arm, shadowing and a ninth alternative. A control that draws the scrutinee twice must give a distinguishable result or be refused. Preserve partial answers.

### M220 — Protect the fallback

On M212's fixed grid, including all three losses and the between-grid control, try one capped allowance sensitive to remaining alternatives. Prove the spending inequality in the Step model and exhibit a tight case. Measure the full gain/loss matrix against M197A with both readings and interruptions. Reject trading away a previous gain silently. Keep constructed cases separate from held-out use.

### M221 — A justified retry omission

Start from M210. Seek a decidable certificate that a second run follows an already completed prefix through its last useful step. Prove equality of the relevant observation under explicit state, cap and stopping conditions. Test fewer_finds, refuted and all six held-out answers. Count saved work net of certificate construction. A proof that the available trace lacks necessary state is useful.

### M222 — Bounds on sums

Follow M213 odd_later through the sum phase. Prove one sufficient condition including the facts dropped, rounding, widths and replay on written guards. Apply to x = y, x+y = 2z+1 with unbounded variables. Include the even neighbour, inadequate fuel and a lost-fact control. State any remaining premise before the run without assuming its success.

### M223 — Iterating a bounded round

Generalise M213's individual-bound phase by an invariant indexed by completed rounds. Give executable sufficient limits and prove preservation or isolate the first obstruction. Recover parity at two, test a third-round case and include an unbounded direction. Do not assume the command runs extra rounds or appeal to M222.

## Seven fields

Use REP197A as landed. Keep word identity and order across faces. Separate pattern counts from classes, certificates from solver claims and pairwise agreement from a table. For local searches normalise under renaming, prove transport back, check the reverse orientation when applicable and retain witnesses. Recheck at least one rejected and one accepted local instance when available. A timeout stays open.

### REP202 — Account for the twelve

Compute the exact difference between REP197Check.excludes with its length guard and the script filter for length-three words. Identify every discrepant mask and class. Either prove the missing naming lemma and a kernel exclusion or give the obstruction. Include short_list, a passing control and a broken shared order. Do not assume 4,405.

### REP203 — Two common fields, certificates

Take the eleven negative classes (97 patterns) left from REP196's thirteen after removing the two star classes. Reconstruct the orbit coverage of compatible tight faces including exchange and reversal. Produce a small Lean replay for at least one complete new class and an indexed ledger for the others. Mutate a face and omit a representative to exercise rejection. Record the two star cases as already proved.

### REP204 — Two common fields, wider search

On the script inventory intersect REP197A survivors with at least two common fields and subtract only the eleven named REP196 classes. Reconcile the expected 230 before running. Use scripts/rep196/look.py privately with deterministic shards and resumable per-class results. Preserve witnesses and all unresolved choices. Compare one unquotiented search and one earlier negative as controls. No global exclusion from this experiment.

### REP205 — Four and five with three shared

Classify the (4,5,3) faces using REP194's method. Reproduce 240 relative orders, prove coverage and give a replayable exclusion or a checked table for each completed type. Measure the effect of these rules alone with consistent orders on the joint inventory. Test inconsistent naming across two faces.

### REP206 — Four contained in five

Repeat independently for (4,5,4), covering 120 types. Test whether deletion of the extra field determines the shorter order. Prove the implication or supply a counterexample and retain the weaker allowed relation. Compare local and simultaneous effects, controlling for reversal.

### REP207 — Five and five on one support

For (5,5,5) check 120 relative orders and 73 exchange orbits. Prove exchange acts by inversion, handle fixed points and distinguish equal supports from equal ordered words. Replay the surviving tables or impossibility certificates and test transport under a nontrivial field permutation.

### REP208 — At most one common field

Reproduce the 28 and 56 script classes separately. Prove the incidence bound in the review and sharpen it using the actual lengths. Join single-omission faces with one more restriction for the largest remaining group. Compare against the same group without the added condition. Give a checked exclusion or a concrete surviving compatible family. Keep the short-word discrepancy separate.

### REP209 — Use the three-face weights

Match the 117 script classes with three common fields to REP198 arrangements using actual compatible tables. Quantify over every allowed triple before excluding a class. Replay kind_least on a matched case or show why no such match exists. Include a weaker arrangement and a cyclic control. Regenerate large weights locally.

## Client observations

### REP210 — Count the generated text

Use REP200 deep_read and deep_follows to instantiate REP201 from the generated definition, without a second hand transcription. Recover 4 true, 8 false and 18 failed for 0–3, and prove bounds with either fuel short. Test a draw collision and duplicate input positions. State where Free suffices and where stronger hypotheses enter.

### REP211 — An unknown pair

Extend the REP200 private reader and text for pairUnknown. Account explicitly for opening the pair and for each recursive call. Prove agreement on known and unknown inputs. Test unused projections, repeated projections sharing one draw, swapped labels and one unit short in each fuel. Keep the generator unchanged.

### REP212 — Can a client realise the balanced tree?

Extract a necessary condition on worlds produced by a precise two-shared-field client fragment. Test REP199.inner. Either give a generated client and prove the observed environment agrees or prove exclusion for the stated fragment. Recover the edge obstruction and an ordinary realisable control. Separate balance from indistinguishability on nine tests.
