# Lean assignments after #1017

[Review](REVIEW-LEAN-AFTER-1017.md) · [Handover](HANDOVER-LEAN.md) · [Previous dispatch](TASK-LEAN-AFTER-976.md#dispatch)

## Dispatch

**Eight independent starts** from [main at #1021](https://github.com/trbarbour/cleap/tree/6e98e1c3dd945540de99df884d82dddcf21c889b). Prioritise M127, M128, REP104 and REP105. M129, M130, REP106 and REP107 can proceed alongside them. Four follow-ups wait for named PRs. None requires a new sibling. These are additional assignments. Check existing local owners before dispatch.

Preserve M110, M113–114, M117–118, M120–126, REP89–90, REP93–95 and REP97–103 with their [previous prerequisites](TASK-LEAN-AFTER-976.md). Keep M114 behind M105. Leave M123 with the owner of the bounded reader. M115, M116, M119 and REP96 have reports.

[Integration log §3.22](https://github.com/trbarbour/cleap/blob/4150aab94a25c65fe9a5bddca502d3843ff3f1c5/doc/integration/merge-log.md) in #1032 records median ready-to-land time rising from 72 to 191 minutes despite lower estimated queue cost from batching. Fill idle research slots first. Stagger heavy builds, leave formed batches intact and use the existing name checks. Claude chooses concurrency and merges. No CI policy change.

## Delivery

For each ID S use a separate owner, branch, worktree, writable store and build outputs. Own new `Cleap/Bridge/S*.lean`, `Cleap/Tests/S*.lean`, lowercase `scripts/s/`, `doc/reports/REPORT-S.md`, `doc/trace/S.md` and per-module registration and audit pins. Keep experimental patches as data in the task directory for disposable copies. No changes to shared generators, live CI, commands, defaults or other studies.

Follow [delivery](STREAMS.md#delivery-for-each-lean-assignment), [checks](CHECKS.md), Lean 4.36.0, L13 and D29. Pin dependencies with at most propext and Quot.sound for correctness, preserving stricter local limits. No choice, holes, native proof shortcuts or new exceptions. Supply an importing positive example, adverse controls, commands, precise observation and first unmet obligation. A checked counterexample or a well-isolated missing lemma is useful.

Freeze the baseline, scope, held-out inputs, budget and thresholds before measuring. Reserve exclusive timing slots. Report paired losses and gains, medians, tails, allocation, failures and replay. Distinguish compiled execution, command timing and proof checking. Keep every predeclared failure visible. Record the exact base. Use no pending imports in an independent start. Budget memory for REP62 and REP72 separately on small machines. Stagger clean builds and reserve a quiet machine for comparisons.

## Independent studies

### M127

**Interruption at the declaration boundary.** On the landed atomic command helper, compare dropping an interrupted command with a private caller that catches and continues. Inject cancellation before registration, during a check and after successful addition but before return. Inspect declaration kind and dependencies, environment extensions and same-name retry. Demonstrate a safe discard or restore boundary with interruption rethrown. Keep every temporary environment isolated. No command or shared atomic helper edits.

### M128

**Classify the original kernel failure.** Investigate the actual M19 route from checking to the catch site. Find where structured depth, heartbeat and interruption information is lost, if anywhere. Prototype a private typed adapter without parsing strings. Feed it a deliberate type error, disabled rule, right evidence stopped by depth and a failure reading a genuine rejection. Preserve existing acceptance and the original exception on unrecognised failures. No diagnostic retry or M116 import.

### M129

**Proof of an input pair without mixed testing.** Extend the M103 totality witness privately for trees of pairs with only numeral leaves. Prove equality to the original reply. Reject proof construction on one hidden unknown, unresolved metavariable or unsupported leaf and retain the whole test there. Test the six tutorial and R1 pair requests individually plus a deep asymmetric pair, repeated subtree and huge unused leaf. Compare proof size and kernel work to M103. No general mixed reader.

### M130

**A fresh-run comparison for M51.** Characterise how a bounded finder depends on its initial active facts. From the same guards compare a fresh run with one seeded by an extra valid derived fact. Seek the smallest example in which fewer remaining slots or a different eviction changes coverage. Require replay of every answer and fixed fuel. Separate changed evidence from a lost reply. No edit driver, M119 import or M114 stream comparison.

### REP104

**Source upper bounds before completion.** On REP51, REP69 and REP76 assume a typed bit world and proved lower bounds for both source counts. Prove each upper bound by subtracting the opposite lower bound from assignment mass. Exhibit a strict gap from failing assignments and a case where using waiting mass as a source bound fails. Test zero mass, an unused draw and a cut. Keep occurrence counts separate from assignments.

### REP105

**When flags cannot decide.** On REP76 construct two texts agreeing at zero fuel on the complete observation available to a count client, including world, flags, budget use and returned values. Require different correct source counts at adequate fuel. Prove no function of just that observation can always decide whether the observed count is right. Name exactly which observation is hidden. Test that adding the text itself separates the pair.

### REP106

**One layer of calls.** Start from two closed bit expressions in the REP76 fragment and a private nonrecursive caller. Compute a sufficient fuel for agreement with an inlined text. Prove or refute name preservation for one draw in the callee, two calls and one shared result. Supply explicit path transport where required. Stop at the first unsatisfied world or reader condition. No generator edits or dependence on REP97.

### REP107

**Stable failure mass.** In a finite typed bit world, identify assignments that can be proved to fail at every larger fuel. Exhibit disjointness from successful assignments and prove that including these failures in the mass accounting can certify exact values before an irrelevant cut is resolved. Include a cut that can later succeed and an empty branch. A single syntactic failure does not justify subtracting every assignment on its path.

## After landing

Verify each prerequisite on main, including through a batch. Compare final interfaces and controls to the [reviewed versions](REVIEW-LEAN-AFTER-1017.md#evidence-and-status) and record a fresh base. Use private implementations only.

### M131

**After M115 (#1023).** Measure settle?, then mix?, then the original test in a disposable copy. Record the actual route per key and compare to the predicted 208/6/2 split. Distinguish pair leaves, tested unknowns and empty inputs. Repeat the 216 clients and the large cases, including the 561 ms miss. Retain the 100 ms reporting rule. No waiver carries over.

### M132

**After M116 (#1025).** Compare the cost of proving every refusal with proving only reasons recovered after a stopped check. Include theorem installation for accepted evidence and prove or state the difference in diagnostic guarantees. Reproduce the 46 cases and test cancellation between phases, a stale reason and repeated checks compiled and interpreted. No second public reader or change to M123.

### M133

**After M119 (#1022).** Isolate the effect of checking whether a divided row is new before building its archive line. Compare two variants with no retained attempts, identical edited states, charging and eviction. Use try_spec, check identical archives and replies, and measure allocations and time by set at capacities 15 and 60. Include cases with no divisions and many redundant attempts.

### REP108

**After REP96 (#1019) and REP91 (#986).** Relate the justified result to countQuery_exact on the common fragment at the root. State the exact agreement and reader hypotheses. Demonstrate where the converse needs additional evidence. Include zero fuel with coins only, a live cut, a wrong world and a non-root start. Keep the raw client and public commands unchanged.
