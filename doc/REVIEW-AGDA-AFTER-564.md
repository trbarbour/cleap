# Agda after #564 — what a client can ask of search

25 December 2026 UTC · [Snapshot](https://github.com/trbarbour/cleap/tree/8aa4ec432e3293efcbafcf96b9b49d281f0ff539) · [Earlier review](REVIEW-AGDA-AFTER-559.md) · [New briefs](TASK-AGDA-ROUNDS.md)

**Keep strict depth first as the reference. Offer rounds for clients that want to reach cheap answers and ask for more. I also recommend exposing the walked stream for one-pass consumption.** A first price limit, a number of answers and a quota of transitions control different things. None bounds wall time. Make those distinctions visible before adding another tuning parameter.

## Evidence and status

The old release checkpoint has cleared. #550, #551, #553 and the ten CA13 and CAF5 PRs have landed. The shared work now includes the compressed selector (#565), common call rule and generator examples (#566), the eighth audit job (#568) and the CA14G study (#573). At inspection six PRs were open repository-wide. I found two published Agda proposals beyond this tree.

| Work | Revision reviewed | CI on reviewed head |
| --- | --- | --- |
| [CA14G](reports/REPORT-CA14G.md), [#573](https://github.com/trbarbour/cleap/pull/573) | Merged, `56f6663c48` | [Passed](https://github.com/trbarbour/cleap/actions/runs/51739018455) |
| [CA14B](https://github.com/trbarbour/cleap/blob/ba9f70e873c59103d40479120046d3c37b766ece/doc/reports/REPORT-CA14B.md), [#580](https://github.com/trbarbour/cleap/pull/580) | Open, `ba9f70e873` | [Passed](https://github.com/trbarbour/cleap/actions/runs/51741739121) |
| [CA11J change 8](https://github.com/trbarbour/cleap/blob/9d8399af29791f8c735e0250faf61c26567e9a85/doc/reports/REPORT-CA11J.md), [#582](https://github.com/trbarbour/cleap/pull/582) | Open, `9d8399af29` | [Passed after roots completed](https://github.com/trbarbour/cleap/actions/runs/51745335460) |

The review covers published code, traces and reports. I cannot infer the state of parked CA14–16 branches. I recalculated the CA14G timings and ran a separate finite model below. I did not rebuild Agda or reproduce heap measurements. The new studies depend only on the merged snapshot. Keep both pending PRs and any refresh with their owners.

## 1. The shared foundation

* **Engine selection.** [Engines](../agda/clients/CA11J/Engines.agda) now distinguishes list, bitwise trie and compressed paths, with two joins apiece. [Certified](../agda/clients/CA11J/Certified.agda) and [Controls](../agda/clients/CA11J/Controls.agda) address the earlier request for explicit identity of duplicate occurrences even at a cut. Keep the bitwise implementation as a comparator. The compressed speedups are compelling on long paths. A frontier with many live versions may pay heavily for persistent updates. Do not infer a new default from a single active path.
* **Generator.** Keep the common [call spine](../agda/src/Link/Spine.agda) and handwritten source controls. The new outer and inner examples and parameter rebinding guard against errors shared by both translations. Retain the wider CA13F controls, including the ignored failure. The general call rule leaves the separate derived recursion-step producer with its reported arity restriction. Test a real three-input recursive step, allocating callee and capture under a binder before removing that restriction.
* **Audit.** The [CA11J table](reports/REPORT-CA11J.md) describes activation as future work. [The trace](trace/CA11J.md) and [check.sh](../agda/scripts/check.sh) supersede that row. Roots runs now. Moving CA11C.Workloads into core is defensible because proofs consume it and the closure passed core checks. Keep measurement forcing on the support side. A failed collector build gives no verdict. Retain the fix using the Nix build directory. Refresh the historical status row in the owner's next report edit.
* **Stream decision for Tim.** Offer [CA13A.Stream](../agda/clients/CA13A/Stream.agda) as a separately named study interface, backed by the walked implementation. Require a certified consuming fold and prefix API, plus a compiled client that drops consumed cells. A prefix stopping at exactly k answers cannot claim to have seen the end marker. Keep Outcome available for clients needing its observation order. Leave publication to a separate decision after CA17E. Preserve CA16A's separate compressed-walk experiment.

## 2. Price limits change order

CA14G's price counts new decisions on a path. A read of an already decided key costs no price but still consumes a machine transition. An initial limit of zero with increments of one enumerates by price. A sufficiently high initial limit gives depth-first order. For an intermediate limit $b$, my proposed reference is **stable sorting of the successful depth-first occurrences by $\max(b,\mathrm{price})$**. The first round keeps all affordable successes in tree order. Each subsequent round adds exactly the next price band in that order. Equal values need distinct positions in the argument.

For example, put a choice with two successful leaves on the left of a fresh root and a single successful leaf on its right. With distinct fresh keys their prices in depth-first order are 2, 2, 1. At first limit 1 the right answer precedes both left answers. At limit 2 all three keep their original order. Changing the first limit after publishing a prefix could therefore invalidate the prefix even though the final bag is unchanged.

[Round agreement](../agda/clients/CA14G/Rounds.agda) gives matching bands for keeping and restarting. The implementation encodes a positive increment as g+1. The lists of parameters do not allow an arbitrary decreasing sequence of absolute limits. Keep the order theorem separate from occurrence coverage. The proposed [RoundsCertified](https://github.com/trbarbour/cleap/blob/9d8399af29791f8c735e0250faf61c26567e9a85/agda/clients/CA11J/RoundsCertified.agda) makes precisely this distinction. `to-engine` requires an exhausted target engine, `from-engine` an exhausted rounds run and `same-bag` both. None promises that a partial rounds run is a depth-first prefix. Keep rounds outside the six interchangeable engines.

### Independent finite check

I enumerated every ordered tree through height two from failure, return 0, return 1 and choices labelled by either of two keys. Starting with three leaves, each level admits three leaves plus twice the square of the preceding count. This gives 21 then 885 trees. I used all nine initial lookup pairs (open, false or true for each key) and first limits 0, 1 and 2.

One interpreter followed all consistent paths left first, recording branch words and charging only first decisions. I stably sorted successes by the proposed key. Another used a stack of pending items, consed deferred choices in reverse discovery order and reopened them in discovery order with both decisions and zero child fuel. I ran to empty and compared branch words, so equal values could not hide a swap.

| Quantity | Count |
| --- | ---: |
| Runs | 23,895 |
| Successful positions | 24,246 |
| Runs differing from depth-first order | 256 |
| Runs disagreeing with the proposed rule | 0 |
| Runs with at least one success and work left immediately after the final success | 2,412 |

This is a bounded test of a conjecture. The last row also explains why the wording “when the client has every answer” needs qualification. A successful left leaf followed by a failing right leaf suffices. Stop just after the left yield and there is still work, even though the list is complete. In [Rounds](https://github.com/trbarbour/cleap/blob/9d8399af29791f8c735e0250faf61c26567e9a85/agda/clients/CA11J/Rounds.agda) `state-of` tests whether both lists are empty. Exhaustion implies completeness for the corresponding history. Completeness does not imply exhaustion. A zero quota can also leave an untouched session reporting cut.

## 3. Responsiveness and memory

[Counts](../agda/clients/CA14G/Counts.agda) equates the sum of kept search work to a single search at the last limit. [Demand](../agda/clients/CA14G/Demand.agda) adds round transitions in its reachability bound. This explains how repeated requests can make progress on finite trees. A client issuing zero-size requests or zero quotas forever makes no such progress. These theorems give no fairness result for arbitrary infinite computations.

I regrouped the [raw samples](../agda/ca14g/recorded/samples.csv) by request. All 36 groups had seven rows. These are elapsed medians in milliseconds, including driver startup.

| Workload | Keep | Restart retaining root | Restart rebuilding root |
| --- | ---: | ---: | ---: |
| Cheap answer at price 12, unit increments | 8.5 | 11.4 | 11.6 |
| Same, doubling | 97.4 | 85.9 | 56.6 |
| Chain of 200, unit increments | 12.8 | 446.0 | 386.7 |
| Same, doubling | 11.8 | 14.5 | 16.9 |
| Triangle 96, doubling | 127.3 | 155.3 | 167.5 |

Doubling overshoots a cheap answer beside expensive failures while helping repeated traversal of a chain. The triangle's depth-first median was 150.9 ms and keeping with unit steps took 157.9. Retain unit increments and the single initial limit. The two opposing timeout examples in the report show why demand alone cannot select a schedule. Treat resource stops as censored runs.

**Try adaptive restart privately.** [Machine.opened](../agda/clients/CA14G/Machine.agda) traverses the waiting list and produces two child items per entry. At limit 18 a full frontier can have 262,144 waiting choices and imply 524,288 child items. Charging one quota tick for reopening says little about latency, even when laziness shifts the cost to a later request. First make reopening interruptible. Separately test switching to restart at completed round boundaries. The theorem `changing` covers such boundaries. Restarting partway through a band can replay a success.

A threshold checked at round end cannot prevent the just-completed round's peak. Counting waiting entries does not bound bytes held by subtrees, decision histories, output or a retained root. The reported 64, 49 and 0.04 MB sampled live at price 18 depend on keeping, restarting with the root and regenerating it respectively. A regeneration function that captures the old tree can lose the benefit. Require a replayable pure source and scope any memory claim to the actual consumer.

## 4. Two distinct client contracts

**Support #580 as a pure bounded consumer.** [Loop](https://github.com/trbarbour/cleap/blob/ba9f70e873c59103d40479120046d3c37b766ece/agda/clients/CA14B/Loop.agda) uses accessibility of remaining work. Keep the work bound in the proof. Preserve the compiled test that puts a failing sentinel in the unused right branch and a control that forces it on a full run. An erased proof on this backend is valuable evidence for the pinned build. A theorem of termination alone says nothing about when the compiled program demands the right branch.

A policy sees the initial empty chunk. Its `more 0` means one transition. A final collection can complete with status cut, and stopping voluntarily discards the session. The prefix and injectivity arguments concern one run. Keep external I/O separate. A first interactive trial should replay a finite command transcript against the pure policy, distinguish cancellation from completion, and record what happens to the final chunk on write failure. Defer that trial until the policy API lands. Do not promise exactly-once output across failures.

**Support #582 as a resumable study interface.** Here `more k quota` has two literal bounds, so `more 1 0` makes no progress. Distinguish these arguments by names or small types at the caller boundary. The constructor and fields of Session are public at the reviewed head. A client can copy a previous state or construct an empty one. The source certificate applies to a history beginning at `by-rounds` and threaded through the requests. It does not certify arbitrary sessions. For wider use, hide construction or expose a checked history alongside a resumable handle. Opacity of `more` controls reduction, not ownership.

The reported threefold execution after projecting a record deserves a permanent compiled regression. Keep the 600-byte-per-transition check as a pinned workload alarm and add a direct work-count control. Copying a computation can stay below an allocation threshold on another workload. Compare consumers using just the chunk, just the residual state and both, with a deliberately duplicating control. CA14G's timing harness used `resume`, so its timings alone cannot establish the cost of `ask` or the new wrapper.

## 5. Dispatch

The release condition on #550, #551, #553 and the earlier ten studies is satisfied. Check local ownership and move ready earlier work through the normal queue, including CA14C before CA15A. Keep the original bases for work already started. Review any old instructions about an optional inventory against today's active gate.

Offer [CA17A–C](TASK-AGDA-ROUNDS.md#dispatch) to otherwise free owners locally, with D–F as replacements. A checks the ordering law, B isolates the long transition and C tests restart. Their files and proofs are independent. Keep code PRs serial at integration and avoid refreshing every parked branch. No trial here changes the default, public interface, audit policy or hosted workflow.
