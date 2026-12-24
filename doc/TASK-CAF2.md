# CAF2 — Check the evidence for each Agda root

**Assigned to Claude Code.** Start from main containing #451. Follow the [shared checks and handoff](STREAMS.md#agda-after-the-joint-review) and read the [independent review](REVIEW-AGDA-THROUGH-451.md). No other new thread is a prerequisite.

Use only `agda/caf2/` plus the report and trace. Read [CAF1](reports/REPORT-CAF1.md), its [runner](../agda/caf1/run.sh) and [the joint review](REVIEW-CA8-CAF1.md). Preserve the original fixtures and observations. Operate on disposable copies, with separate caches per policy. Keep deliberately adverse examples outside the pilot.

1. On the pin run MainI6990, MainI9032 and MainExplicit under the pilot's strict warning policy and CAF1's diagnostic settings. Record effective flags, import modes, type check, proof of expected value, compilation, exit and actual output separately. Compare against the recorded results. Explain any change including #6990 warning sensitivity. Separate a warning barrier from eliminating an unsound rule. Reuse already available candidates if useful.
2. Build a fail-closed classifier. Require a complete case inventory, the right stage and diagnostic for expected rejections, and positive controls. Test it on known failures and mutated logs with a missing or duplicate case, unknown mode, unrelated error, crash, empty output, changed Boolean and broken control. Separate reproduced defect, excluded targeted behaviour and inconclusive evidence. Never report a clean candidate on partial input.
3. Provide a command taking one or more primary roots. Use fresh dependency graphs, resolved paths and actual options to audit transitive imports, including builtins and libraries. State the trusted boundary. Fail on unresolved modules or silent mode changes. Demonstrate on Search.Consumer and selected CA8 and CA9A/B/C core roots, plus a disposable indirect disallowed import and a passing twin. Allow future roots without waiting for other threads.

Report the exact commands and machine-readable outcomes, including what remains unchecked. Propose a narrow CI check with cost. No changes to shared CI, toolchains, prior evidence or upstream. Escalate a live affected claim immediately.

Submit one PR with `doc/reports/REPORT-CAF2.md` and `doc/trace/CAF2.md`. Include a minimal replay, negative controls, limitations and a recommendation.
