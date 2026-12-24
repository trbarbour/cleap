# CA10F — A source-linked workload with sharing

**Assigned to Claude Code.** Start from main containing #451. Follow the [shared checks and handoff](STREAMS.md#agda-after-the-joint-review) and read the [independent review](REVIEW-AGDA-THROUGH-451.md). No other new thread is a prerequisite.

Test the candidate host beyond a single chain. Begin with [Translated](../agda/src/Translated.agda)'s ranked and rankedLast. Replay their source agreement on the actual generated trees. Show how changing the observing projection affects order, sharing and fuel. Retain an independent expected bag.

1. Build a scalable relative of these programs. Bind x once from upTo n and return (x, upTo x) with that same x. Under full observation expect each (x,y) with 0 ≤ y ≤ x ≤ n once, hence (n+1)(n+2)/2 positions. Check the bag independently by enumerating the inequalities. A fresh second draw for the bound must allow an impossible shared pair for n ≥ 1.
2. Use a local generated declaration if supported. Otherwise compose generated calls explicitly with the existing supply convention. State exactly which syntax was generated, how it is associated to the source, and where the proof starts. Construct a Translation for variable input and apply the CA8 certificate at arbitrary fuel. If blocked, isolate the missing lemma, retain the checked fixed cases and mark any larger timing-only family unverified.
3. Compare full observation and a clearly specified projection. Distinguish mapping over completed pairs from evaluating a lazy projection. Check zero, shallow cut, near exhaustion and exhaustion, with exact small outputs and position counts. Run the common protocol at manageable sizes (start at 2, 4, 8, 16). Report cost per emitted occurrence and peak residency. Contrast independent draws separately since the workload changes.

Expose a tree constructor and test vectors for the coordinator to run unchanged on another store. Do not modify the shared generator registry.

Submit one PR with `doc/reports/REPORT-CA10F.md` and `doc/trace/CA10F.md`. Include a minimal replay, negative controls, limitations and a recommendation.
