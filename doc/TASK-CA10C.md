# CA10C — Account for the baseline search cost

**Assigned to Claude Code.** Start from main containing #451. Follow the [shared checks and handoff](STREAMS.md#agda-after-the-joint-review) and read the [independent review](REVIEW-AGDA-THROUGH-451.md). No other new thread is a prerequisite.

Test the source-level model in [the review §3](REVIEW-AGDA-THROUGH-451.md#3-performance-has-a-concrete-suspect). Use the unchanged list store and generated query. Work independently of any proposed replacement.

1. Count bindings visited, matched bits and terminal calls separately in an instrumented model. Prove projecting away counters recovers the original lookup and search outcome, including cuts. Check the identifier recurrence against the generated definition. Tabulate observed counts versus the three formulae for zero, one and several larger inputs. Check the last lookup on a cut. Exercise a repeated identifier and an early mismatch so a hard-coded depth model cannot pass.
2. Follow the shared measurement protocol. Time the **uninstrumented** baseline separately. Compare spine demand, full consumption and ordinary rendered output. Include a matched traversal of already constructed numerals or a simple direct enumeration as a control. Account for work shared by laziness. Report allocation and residency separately from time. Bound or sample expensive counter runs explicitly.
3. Compare measured growth with visit and bit counts. Where feasible, change only prefix overlap on a synthetic chain with equal identifier lengths at each corresponding depth and identical outcomes. Predict the change before measuring. Check the distinct-key premise and include construction costs. Explain any disagreement and what would falsify the lookup hypothesis.

Hand off raw samples, the independent count check and a diagnosis. Distinguish measured CPU costs from a source reduction count. Leave replacement design to CA10D.

Submit one PR with `doc/reports/REPORT-CA10C.md` and `doc/trace/CA10C.md`. Include a minimal replay, negative controls, limitations and a recommendation.
