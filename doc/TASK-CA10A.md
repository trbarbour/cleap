# CA10A — A small certificate for answer occurrences

**Assigned to Claude Code.** Start from main containing #451. Follow the [shared checks and handoff](STREAMS.md#agda-after-the-joint-review) and read the [independent review](REVIEW-AGDA-THROUGH-451.md). No other new thread is a prerequisite.

Can a client depend only on the source, the outcome and a reader of positions? Turn JointAnswers in the [joint review](REVIEW-CA8-CAF1.md#appendix-the-two-joint-proofs) into checked code. Preserve its distinction between any fuel and exhaustion.

1. Isolate `Answers` and its elementary consequences from provider imports. Keep the four fields, including agreement of the two forward maps. Separate adapters for CA8 and the source evaluator. Give an introduction lemma from a position-to-derivation injection, an exhausted bijection using that injection, and an arbitrary CA8 Translation. Make this usable by a provider with no `this-run` equation.
2. Prove `one-bag`, `part-of` and pointwise uniqueness of inverse lookup for a **fixed** reader. Put `one-score` in a client. Demonstrate two budgets and comparison to the reference on up-to and two-zeros. Compile a small consumer. Report the actual import closure, generated dependencies and remaining scheduler references, including indirect ones through type definitions. Identify the minimum extraction needed if the existing imports prevent isolation.
3. Construct the always-empty cut and a consistent swap of both forward maps on two-zeros, with inverse adjusted. Exhibit the failed commuting equation against the original reader at a named occurrence. Recheck the fixed-reader rejection. State a separate provider law that excludes this swap and discharge it for CA8.

Hand off a checked client and the exact introduction signature. Keep progress separate. Do not expose tree, fuel or scheduler indices on the consumer record merely to simplify an adapter.

Submit one PR with `doc/reports/REPORT-CA10A.md` and `doc/trace/CA10A.md`. Include a minimal replay, negative controls, limitations and a recommendation.
