# CA10D — A persistent decision trie

**Assigned to Claude Code.** Start from main containing #451. Follow the [shared checks and handoff](STREAMS.md#agda-after-the-joint-review) and read the [independent review](REVIEW-AGDA-THROUGH-451.md). No other new thread is a prerequisite.

Implement a private persistent binary trie keyed by the actual bit lists. Put an optional binding at each node, including the root. Preserve existing descendants on prefix updates. Use the semantics of the list's newest binding.

1. Prove CA9B's empty, same-key and different-key laws. Instantiate its client result and check the JointStores argument from [the appendix](REVIEW-CA8-CAF1.md#appendix-the-two-joint-proofs) with the new store. State where compatibility is needed for union. Include the opposite orientation of a conflicting append as a negative control.
2. Define search using trie lookup and path copying. Relate states by all lookups. Prove **ordered outcome equality including status** for related states, every tree and every fuel. At a fresh split prove each successor related separately to its list counterpart. Transfer the CA8 position reader along the equality. A sequential client theorem alone leaves sibling independence open.
3. Check the empty key, strict prefixes in both insertion orders, shadowing, repeated decisions and two children revisiting the parent's split. Show a leaking-sibling mutant fails. Compare compiled list and trie under the common protocol, including shallow cases. Count rebuilt nodes and distinguish total allocation from retained memory. Include an input on which the trie loses if one occurs.

Export a drop-in function on the existing Tree type and the agreement theorem. Keep the list baseline. Recommend adoption only for workloads with credible improvements after accounting for copying and proof cost.

Submit one PR with `doc/reports/REPORT-CA10D.md` and `doc/trace/CA10D.md`. Include a minimal replay, negative controls, limitations and a recommendation.
