# When can I use CLeaP?

Independent assessment of the Lean implementation at [73d6ec9](https://github.com/trbarbour/cleap/tree/73d6ec9bcf1d7d2f39282d86f8a846a5bebb0422) · 26 December 2026 · [First session](GETTING-STARTED.md) · [Tutorial](TUTORIAL.md)

**Try it now.** Start with a small relation over natural numbers where you already know the answers. You can write the relation, ask it questions and use a generated mathematical statement in a Lean proof. Expect to spend more time learning which forms the generators accept than learning the constraint notation.

I would use this checkout for experiments and for small proofs whose hypotheses I can inspect. I would pin the revision for a downstream project. I would wait before relying on predictable performance, a stable external package interface or general completeness across a whole language.

## What is established

| Capability | Evidence on main | Limit that matters to a user |
| --- | --- | --- |
| Write a relation with unknowns, guards and public inputs | [Interval](../Cleap/Bridge/M2Client.lean) and [pair](../Cleap/Bridge/G4Tutorial.lean) | The author still chooses a graph, rules, request and run. |
| Ask for one witness, exclude a proposed value or prove absence | [Interval checks](../Cleap/Bridge/M2Tests.lean) and [case splits](../Cleap/Bridge/M9Tests.lean) | An unanswered request can reflect a missing rule or a bounded search. |
| Check supplied arithmetic evidence | [Exact integer bound tightening](DECISION-M48.md) and [confirmation tests](../Cleap/Bridge/M48ConfirmTests.lean) | A check can succeed even where automatic discovery is too expensive. Checking can itself hit a limit. |
| Reason about the relation independently of one run | [Recursive client](../Cleap/Bridge/V5Client.lean) and [source semantics](../Cleap/Source/) | Read each generated statement. Eventual representation differs from enumerating every answer. See Q25–26 in [Design](DESIGN.md). |
| Check dependencies constructively | [Architecture](ARCHITECTURE.md) and [audit](CHECKS.md) | The project stays on Lean 4.36.0. A change in upstream proof dependencies can require substantial work. |

The strongest result for a first user is the connection between a query and an ordinary theorem. For the interval example, Lean proves that a proposed natural number is in the graph exactly when it lies between the endpoints. This lets a client prove something about a day that the displayed witness never mentioned.

## What the recent work predicts

Three recent results illustrate different stages of readiness.

- **Shipped.** [M103](reports/REPORT-M103.md) avoids traversing unused explicit numerals for the totality check. An unused input of 10^30 works in its example. A large number actually read by a guard can still exhaust resources. The [timing decision](DECISION-M103.md) records two accepted exceptions.
- **Proved in a study.** [M105](reports/REPORT-M105.md) carried 23,389 of 24,755 negative replies across generated edits. This is promising for interactive use. It establishes a conditional reuse result on a particular workload. Users do not yet get an incremental session from that theorem.
- **A measurement that changed the recommendation.** [M102](reports/REPORT-M102.md) found a compiled optimisation roughly neutral in the actual command. Measure the interaction the user will run, including elaboration, proof checking and diagnostics.

The [integration log, §3.22](integration/merge-log.md) records **239 changes in just under 26 hours** across the repository, including Agda, infrastructure and documentation. Batching used 782 queue minutes against an estimated 3,030 serially. Yet median time from ready to landed rose from 72 to 191 minutes across the two samples. A busy day is poor evidence for a release date. In particular, a study, its integration and adoption in a public command are separate events.

## Outlook if this pace continues

These are planning estimates from the snapshot, with no release commitment. Confidence falls quickly beyond the first few weeks.

| Horizon | Likely at the current research mix | What would demonstrate readiness |
| --- | --- | --- |
| Now | A useful laboratory for small arithmetic relations, sharing and generated proofs | A new user can change a query and explain a witness, an exclusion and an unanswered request. |
| Next 1–2 weeks | More precise boundaries on diagnostics, evidence reuse and finite counting. Some local improvements can reach the commands after review. | The same small client runs on a fresh checkout. An invalid proof and an interrupted check give distinguishable outcomes. |
| 1–2 months | A credible pilot on one class of real problems if someone owns the user workflow. Otherwise expect much broader evidence with similar setup effort. | A separate client builds against a pinned dependency and solves a held-out problem without importing a test module or writing private glue. |
| 3–6 months | A usable specialist Lean library is plausible with a deliberately limited supported fragment and a maintained interface. General Curry-like coverage and production predictability remain uncertain. | Documented compatibility, reproducible builds, resource bounds or explicit stops, and independent users repeating the pilot after upgrades. |

## The next test I would run

Turn the tutorial's two-day allocation into a **weekly scheduling problem**. Start with two people and fixed availability. Ask for one feasible plan, exclude a particular plan, then remove enough availability to make every plan impossible. Change one capacity and repeat. Keep the result domain small enough to check independently by enumeration.

Record the first unsupported expression, any manual proof or rule selection, normal and worst elapsed times, and whether an explanation identifies the conflicting constraints. Count how many changes the user makes outside the problem statement. Those observations give a better guide to the next month of development than another total of merged PRs.

I would give one thread continuing responsibility for this client. Keep the research threads running in parallel. Before each proposed adoption, test the current command on the same client and preserve the answer, proof scope and failure behaviour.
