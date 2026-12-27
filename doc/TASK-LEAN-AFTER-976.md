# Lean assignments after #976

[Review](REVIEW-LEAN-AFTER-976.md) · [Handover](HANDOVER-LEAN.md) · [Earlier briefs](TASK-LEAN-AFTER-928.md)

## Dispatch

**Fourteen independent starts** on [#1005](https://github.com/trbarbour/cleap/tree/d4b040b4e08da41f331411834f5893cb8300a5ec). Start M116, M117, M120, REP93, REP96 and REP97 first. M118–119, M121–122, REP94–95 and REP98–99 can run alongside them. Eight more studies have separate prerequisites below. Claude checks local ownership, schedules and merges. No new assignment needs a sibling.

Preserve M110, M113–115, REP89 and REP90. M113, REP89 and REP90 have their named inputs on #1005. M114 still needs M105 and M115 needs M103. Keep the earlier briefs and their tests. Tim accepted both M103 exceptions in [#1015](https://github.com/trbarbour/cleap/pull/1015). Keep CI and the Agda stream with their owners.

## Delivery

For each ID S use a separate owner, branch, worktree, writable store and build outputs. Own new `Cleap/Bridge/S*.lean`, `Cleap/Tests/S*.lean`, lowercase `scripts/s/`, `doc/reports/REPORT-S.md`, `doc/trace/S.md` and per-module registration and audit pins. Keep experimental patches as data in the task directory for disposable copies. No changes to shared generators, live CI, commands, defaults or other studies.

Follow [delivery](STREAMS.md#delivery-for-each-lean-assignment), [checks](CHECKS.md), Lean 4.36.0, L13 and D29. Pin dependencies with at most propext and Quot.sound for correctness, preserving stricter local limits. No choice, holes, native proof shortcuts or new exceptions. Supply an importing positive example, adverse controls, commands, precise observation and first unmet obligation. A checked counterexample or a well-isolated missing lemma is useful.

Freeze the baseline, scope, held-out inputs, budget and thresholds before measuring. Reserve exclusive timing slots. Report paired losses and gains, medians, tails, allocation, failures and replay. Distinguish compiled execution, command timing and proof checking. Keep every predeclared failure visible. Record the exact base. Use no pending imports in an independent start. Budget memory for REP62 and REP72 separately on small machines. Stagger clean builds and reserve a quiet machine for comparisons.

## Independent command and arithmetic studies

### M116

**Resource failure versus bad evidence.** On M19 and M98 classify what callers can observe after failed checking and failed diagnostic reduction. Use a private harness with independent depth and heartbeat budgets. Ensure interruption propagates, resource exhaustion never asserts a wrong line, and a retry under the same name works. Test an early disabled entry, a computed environment and a long computed derivation. No M107 code or replacement reader.

### M117

**Evidence outside derivations.** Map the refusal order for freeN and sum evidence with and without a value equation. Construct cases where row count is correct and the first real arithmetic check needs a large numeral. Compare to a wrong multiplier count and an absent rule. Prove a sufficient condition for skipping input inspection or isolate the first indispensable read. Keep scope and first reason.

### M118

**Why dividing loses a point.** On M46 and M56 generalise the example 2a + 2b ≥ 9, b ≥ 3a. Separate preservation of feasible points from preservation of the finder's candidate. Prove an infinite family of missed witnesses or a positive subclass with explicit side conditions. Include negative coefficients, sign reversal and a primitive row. No new divisor order.

### M119

**Reusing divisor work after deletion.** On M51 model a tried pair by fact contents and divisor. Find when dropping a premise or a derived fact invalidates skipping it. Exhibit a stale entry under slot reuse and prove a sufficient invalidation rule for a single edit. Count invalidations against clearing everything. Replay every retained conclusion on the edited system.

### M120

**Measure reading the reply.** Using M81 and the landed command isolate record construction, reduction of projections and rendering. Compare reading all fields together against separate reads on identical terms. Check failure and unused fields. Pin message bytes, whole-reply validation, allocations and command time. Keep evidence search fixed and avoid pending M103.

### M121

**Real derivation lengths.** Collect accepted derivations from landed clients and existing generators with their provenance. Measure reference distances, shared uses and distance from both ends. Seek a genuine application producing at least 50 lines without padding. Record failures and separate elaboration from checking. Deliver a replayable corpus or a precise negative result. No alternative checker.

### M122

**Deletion of guards in explanations.** On M98 define a partial embedding of retained guard positions back into the source, including rows for equations and the separate value premise. Prove lookup preservation under a stable subsequence and test repeated identical guards, a removed premise and a swapped equation. Work on source-to-row correspondence only. No support extraction or public messages.

## Independent representation studies

### REP93

**Counts by exact support.** Formalise the recurrence in the [review](REVIEW-LEAN-AFTER-976.md#fixed-orders-and-surplus-tails) from the deletion equations alone. State a subtraction-free version. Check the singleton and two-letter exclusions for absent nonempty extras and tabulate the separate empty cases. Test repeated extras and a repeated empty tail. No gluing assumption beyond the explicit equations.

### REP94

**How many tight faces can coexist?** Using REP62 and REP74, assume a collection of six-field tight restrictions of one seven-field set. Bound the number of distinct missing letters by checking consistency on intersections. Try to exclude five. Prove the renaming reduction and check a compatible pair. State any completeness premise explicitly. Do not import REP89 or assume any surplus.

### REP95

**One absent extra on six letters.** Use REP71 and the five-field tables of REP62. Look for 327 distinct tails including the empty one with a missing nonempty extra of length three. Normalise names, give a kernel-checked witness or checked exclusion and record which pair orientations extend. Include a present extra as a control. This is a face study, independent of the seven-field search.

### REP96

**When an exact flag survives a cut.** On REP69 and REP76 give a private result type distinguishing a count of the explored term from a count justified for the text. Derive a sufficient condition from existing agreement, completeness and fuel hypotheses. Check zero fuel, exhausted node budget, an unused unknown and a branch cut before the first answer. Do not equate an empty queue with source completeness.

### REP97

**Transport a typed world below the root.** On REP77 change every program name by the same path suffix. Prove injectivity, preserve cardinalities and transport lookup and count for a fragment, or locate the first root-only operation. Test the empty suffix, a stale root name and a colliding unrelated path. Keep calls and generator changes out.

### REP98

**Indistinguishable shared coins.** On REP75 construct two concrete four-field environments with the same all-fields tree on selected pieces, sharing a coin differently. Find a separating continuation and test every possible first field. Give a decision tree or a checked obstruction for this family. Do not infer a global eighteenth order from one failed strategy.

### REP99

**Choice-place freshness.** On C6 and REP18 determine whether a syntactic discipline on two separately supplied pieces and their environment implies the required avoidance after substitution. Check a private toss, alias, repeated run and two sites with the same number. Distinguish renaming the whole observation from preserving literal labels. No assumption that the generator enforces freshness.

## After landing

Require each named input on main, including through a batch. Compare the final declarations, controls and integrated checks with the [inspected heads](REVIEW-LEAN-AFTER-976.md#evidence-and-status). Start each study from a recorded landed SHA.

### M123

**After M107 (#994).** Revise the numeral patch in a disposable copy. Preserve the ordinary reader when flattening fails. Avoid unbounded place reduction on both original and computed terms. Keep cancellation and the original failure when no reliable explanation fits. Repeat all 57 controls, the 400-line case and a computed input that defeats flattening. Measure peak memory under a cap. No acceptance extension.

### M124

**After M106 (#1003).** Measure divided-first with original-row fallback. Compare reserved, shared and extra budgets separately. Include all 24 lost cases and held-out primitive rows. Count divisions and replay on originals. Report displaced successes as well as recovered points.

### M125

**After M109 and M105 (#982, #969).** Retain the M53 outcome and request parents only on an edit or explanation. Compare eager extraction and fresh M53 for identical edit streams. Include unused edits, removed parents and changed coefficients. Account for retained memory. Keep M114's certificate transport comparison separate.

### M126

**After M108 and M101 (#996, #949).** Check whether compaction and support extraction commute for accepted evidence. Compare exact lists, membership and sufficiency separately. Include an unused malformed line, duplicates and a zero multiplier. Reject invalid originals before either transformation.

### REP100

**After REP81, REP82 and REP84 (#1001, #981, #985).** Derive the two global extras from a 1,959-tail cover in one theorem. Carry word validity, multiplicity and the empty demand to the face and erasure lemmas. Check coincident extras and a six-letter failure. Finish with a precise residual case split independent of REP89.

### REP101

**After REP85 and REP91 (#983, #986).** Join the two translation routes on a generated example with an actual change of labels. Identify the common fragment first. If no such example exists there, prove why and isolate one missing constructor. Test world transport, reversed labels and a wrong final demand. Keep the reader assumption explicit.

### REP102

**After REP86 (#991).** Seek a single known environment in which both last orders are indispensable for different states. Use shared coins and actual pieces. Supply separating pairs agreeing on every other order or a proved omission theorem under explicit restrictions. Check the existing apart control.

### REP103

**After REP87 (#1007).** Attack Shared with one overlapping place and bounded hidden tosses. Align competing ends of the piece using yy and y12. Give a proof for the fragment or actual terms passing all nine observations and separated by a client. Reproduce collision and preserve observable labels.
