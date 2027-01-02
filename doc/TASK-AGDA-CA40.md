# CA40 and CAF27 for the Codex programming agent

[Review](REVIEW-AGDA-CA39.md) · [Handover](HANDOVER-AGDA.md)

## Dispatch

**Thirteen independent starts** on [main through #1812](https://github.com/trbarbour/cleap/tree/5db1ff213bb5bfdeff0ac48fdbcfa8a06a493f42). Start A, B, D, F, I, K and CAF27 first where capacity permits. C, E, G, H, J and L are independent too. [M–P](#after-landing) wait. Use this brief separately from the implementation base.

Finish [CA39](TASK-AGDA-CA39.md#after-landing) with the existing owners. Q–T have their required landings, including E for R. Check assignments, worktrees and branches first, including K, M, N and O of CA39 and CA23L. No duplicate work or stacked PRs. Codex chooses concurrency, queues checks and handles merges.

**Keep one Codex thread for [CAU1](TASK-AGDA-CAU1.md).** Prioritise Tim’s first obstacle. Otherwise finish the [existing capped exercise](TASK-AGDA-CA39.md#dispatch) on its separate #1761 checkout. Check that a returning reader can locate the selected counter, predict the bounds at credit 5, verify the answer at 11 and return to the original tutorial without losing edits. Record the first mistaken prediction, if any, and recovery in the CAU1 report. Keep earlier guide pins and a single owner.

All numbered work stays private. Use the [report links](REVIEW-AGDA-CA39.md) and landed sources.

- One worktree and build directory per study. For CA40A use only `agda/clients/CA40A/`, `agda/test/refused/CA40A/`, `agda/ca40a/`, `agda/caf3/inventory/CA40A.tsv`, `doc/reports/REPORT-CA40A.md` and `doc/trace/CA40A.md`. Substitute each code throughout. CAF27 owns only `agda/caf27/`, its report and trace. Use disposable copies for mutations.
- No pending study or sibling supplies code, expected answers, performance baselines or proof premises. Leave earlier studies, shared APIs, generator, format, policy, workflows, pin and coordinator files untouched. Use the [single queue](../CLAUDE.md#pull-request-integration) and [integration rules](CHECKS.md). Stagger full checks and reserve exclusive timing slots across streams.

## Acceptance

Connect proofs to the actual landed definitions. State coverage, initial decisions, fuel, order, multiplicity and status where relevant. Include a smallest negative control and a passing neighbour. If a conjecture fails, check the counterexample and prove the useful restriction. Record the base, file roles, commands, results, unresolved assumptions and CI-only checks.

Follow the [two audit classes](ARCHITECTURE.md#agda-audit-classes-and-strictness). Use safe Cubical-compatible checking with fatal warnings. No postulates, holes, unchecked recursion, primitive declarations, builtin bindings or provisional imports in audited code. Keep Strict in approved support. Import required builtins explicitly, including uses in dropped definitions. Inspect inventory proposals and actual import closures. Check refusal discovery and expected diagnostics. Run focused checks, `agda/caf2/run.sh roots` on new core roots relative to agda, the trace check and `CLEAP_AGDA_BASE=5db1ff213bb5bfdeff0ac48fdbcfa8a06a493f42 agda/scripts/check.sh` on clean tracked sources. For later starts substitute the selected landed SHA.

For executable studies compare actual output with an independent model, inspect generated calls and count inner work with matched demand. Measure separately under normal optimisation, interleaving seven rounds after warm-up where practical. Measure peak live data separately with frequent full collections, including a sample near the end. Report startup, request counts, median and range, allocation, live-data method, raw samples and timeouts. Distinguish formal bounds from compiled behaviour.

Keep costly closed proofs in separate leaf modules included in the core audit and the study’s roots. Verify that the intended check still runs by breaking a copy. No change to production defaults, shared formats, pins, trust rules or external communications.

## CA40A

**Characterise every minimum.** Starting from CA39A’s row lower bounds, show that equality of total guard count forces exactly the active rows, all compulsory earlier positive depths and one last survivor per row. Derive equal lengths and descending ranks for wanted pairs in any two minima. Treat empty H separately. Include repeated deletions and a competitor using an inactive row. Leave selection to CA39Q.

## CA40B

**Prove the fuel calculation.** Derive the question cost min(i+1,n−1) for the ith survivor starting at zero from the actual named draw. Lift to CA37B.Rows.beside-search with empty supply. Prove the ordered output at each fuel and the exhaustion criterion using the maximum over all paths. Include a rejected deepest pair, a singleton and both CA39P separations. State any missing invariant on names. Assume nothing about minima.

## CA40C

**Compute the count without listing extras.** Given a bound k, compute min(k+1, minimum) from the Boolean triangle. Prove agreement with CA39A including empty input and zero budget. Count calls to H and retained cells on sparse and dense families including y = 1. Compare allocation with materialising the guard list. Supply a standalone statistic only. No changes to the Q selector.

## CA40D

**Reuse one more intersection.** For a fixed family, key a packed triple by three distinct original occurrences. Prove permutation independence of visible membership and stability under a further joint using CA39D. Exercise different hidden witnesses and equal counts with incompatible images. Count potential hits and storage on recorded or regenerated traces before building a cache. Leave pair eviction and zeros to R.

## CA40E

**When may a duplicate disappear?** For exact union size, remove later occurrences certified to have the same visible image. Prove preservation under hidden renaming and give a low-credit example where the same operation changes the ledger or interval. Measure detection cost on repeated images and all-distinct controls. Do not apply this to occurrence-sensitive replies or reuse ledger positions.

## CA40F

**Try a second visible split.** Apply CA39F separately to each child at most once, keeping occurrence order and passing only unused credit. Prove disjoint coverage, enclosure and the total payment bound. Compare direct, one level and two on a balanced partition, a skew partition, hidden aliases and held-out misses. Report intermediate widths and exact-answer cost including both failed probes.

## CA40G

**Explain a missed separator.** Derive a certified fixed visible bit from a chain of equalities ending at a hidden literal. Attempt one split using that evidence when literal marks fail. Require a satisfiability treatment for contradictory chains and a negative case with a free representative. Compare proof preparation and fallback costs with CA39F. Keep this separate from recursive splitting.

## CA40H

**Isolate the cost of forcing.** On a single CA39H direct turn compare boundary only, stride 16 and a private control that demands both intermediate endpoints but discards them. Prove the control preserves boundary publication and payment. Inspect compiled demand and peak live data at equal solve counts. Include tiny inputs and a family where retaining observations ends early. Leave regional schedules to S.

## CA40I

**Replay from a later anchor.** Split a trusted CA39I history at a second recovered command boundary. Prove when checking the prefix once and the suffix from that owner agrees with full replay. Count repeated transitions and retained metadata. Show why a matching printed line alone fails, including zero complete lines and a sealed restart. No interruption model changes or duplicate of T.

## CA40J

**Test the file assumptions.** In a disposable directory implement a fault-injection harness for CA39J’s single-writer protocol. Stop before and after each sync, replacement and reopen. Include short writes, a malformed complete line and appending via a stale handle as a negative control. Compare visible bytes and discarded suffix with an independent model. Separate process termination from power loss. Never read user transcripts.

## CA40K

**Remove one redundant check.** Use CA39L on reachable looks with at least two queues to bypass the global verdict. Prove the whole sequence of publications and carrying state unchanged under split grants. Keep empty and singleton cases intact. Measure actual demand on numeric and open examples, including a transition from two queues to one. No extra final display.

## CA40L

**How much can a cap save?** For CA39G’s fixed client-first policy, compare actual paid counts at equal offered credit. Characterise the earliest point where clipping changes termination and prove an upper bound on saved work or exhibit increased spend. Include zero remainder, an open final interval and exact closure at the handoff. Keep the schedule fixed and report saved solves separately from time.

## CAF27

**Reassess the current split.** Extend CAF26’s post-#1757 population without double-counting its first four runs. Start collecting now. Evaluate at twenty post-landing Agda runs or a study or share lasting at least 1,600 seconds, whichever comes first. Include overlapping runs, skips, cancellations and retries. Separate creation delay, runner wait, execution, last required completion and machine minutes. Replay moving heavy groups within seventeen studies and four shares on copies, checking coverage exactly once and testing on later runs. Report missing logs explicitly. No workflow edits.

## After landing

Use fresh main containing each named result and verify the statement before importing it. Keep the same ownership and checks. If a premise fails, record the obstruction or use the proved restriction.

- **CA40M after CA39M.** Resolve whether gaps of three occur arbitrarily late at limit three. Give a repeatable reachable family or a cutoff with a suffix invariant. Check the limit-two boundary and impossible prefixes. Keep the no-initial-decisions premise.
- **CA40N after CA40A and B.** Prove reply equality for minimum supports at every fuel or isolate the first failure in the rank argument. Instantiate the names-fail one-guard and genuine two-guard branches. Check the [independent enumeration](REVIEW-AGDA-CA39.md#independent-check) through six. Preserve route priority.
- **CA40O after CA39K and CA40K.** Compose the optional final singleton read with the cheaper multiple-queue look. Prove unchanged resumption and compare clipped widths, lower-bound gains, allocation and latency by credit.
- **CA40P after CA39N and O.** Compare the two landed input boundaries on a common adversarial corpus. Identify where size checks precede allocation, and test refusal order across chunk splits and reset. Keep the formats separate. If the alphabets differ, compare resource accounting only.
