# CA10B — An independently justified right-first search

**Assigned to Claude Code.** Start from main containing #451. Follow the [shared checks and handoff](STREAMS.md#agda-after-the-joint-review) and read the [independent review](REVIEW-AGDA-THROUGH-451.md). No other new thread is a prerequisite.

Implement a second provider over [Kics.Runtime](../agda/src/Kics/Runtime.agda). Recurse right before left at **every** open split and combine the results in that order. Keep the existing bit meanings, branch-local decisions and per-path fuel. A wrapper reversing the original output cannot test the provider boundary.

1. Prove the same status for every starting state, tree and fuel. Prove reversal of the list or give a position bijection with an explicit order theorem. Map each position back to the same labelled derivation under that correspondence. Establish injection even at cuts and a bijection on exhaustion with that forward map. Use structural recursion or transport the existing proofs along a checked correspondence.
2. Compose with an arbitrary `Translation` from [Certificate](../agda/src/Search/Certificate.agda) at empty decisions. Export these facts separately for the later Answers adapter. Compare bags on exhaustion with the source or CA8. Give an exhausted example with unequal lists. Explain why the original `this-run` fails there.
3. Test failure, an already decided choice at zero fuel, an open zero-fuel cut, an asymmetric nested cut, shared decisions and equal-valued distinct occurrences. A deliberately reversed bit interpretation must fail a label-sensitive test even if a bag survives. Run a compiled small case and report which observations force evaluation. Distinguish list order from actual evaluation order under laziness.

Hand off the provider, the reader and its agreement lemmas. Leave scheduler selection and store optimisation out of this task.

Submit one PR with `doc/reports/REPORT-CA10B.md` and `doc/trace/CA10B.md`. Include a minimal replay, negative controls, limitations and a recommendation.
