# CA10G — Compatible occurrences for dependent sequencing

**Assigned to Claude Code.** Start from main containing #451. Follow the [shared checks and handoff](STREAMS.md#agda-after-the-joint-review) and read the [independent review](REVIEW-AGDA-THROUGH-451.md). No other new thread is a prerequisite.

Does [CA9C's pairing argument](../agda/clients/CA9C/Pairs.agda) survive when the first observation selects the next computation? Work with finite Runtime trees. The target for each fixed initial δ and final z is a bijection

`Derivation δ (t >>=ᵀ k) z ≅ Σ a . Pairs δ t a (k a) z`.

1. State local hypotheses on value equality and decision reports explicitly. The right side runs both parts from the same δ with compatible extensions. The left side threads decisions. Prove the maps and both round trips. Track final lookup as the least union, up to lookup equivalence. Reuse CA9C lemmas where possible. Justify removal of decisions introduced by the first half when reconstructing the independent second derivation.
2. A final z can arise via several intermediate a. Try tagging the intermediate result, applying the fixed-fibre Joint argument and proving the occurrence decomposition on forgetting the tag. If the general result stalls, deliver the tagged theorem and a precise residual obligation or counterexample. Keep the multiplicity of distinct intermediate derivations even if k ignores the value.
3. Test a value-dependent continuation, failure, unread decisions, repeated shared keys, a conflicting choice and a constant continuation with duplicate answers. Recover CA9C's 2, 2, 1, 0 and three-compatible-pairs examples by specialisation or explain the exact restriction. Give one invalid simplification and its distinguishing occurrence.

Separate compatibility from equality of a single key. Report what can be reused in Lean and what still needs a source bridge. Leave general library extraction for review.

Submit one PR with `doc/reports/REPORT-CA10G.md` and `doc/trace/CA10G.md`. Include a minimal replay, negative controls, limitations and a recommendation.
