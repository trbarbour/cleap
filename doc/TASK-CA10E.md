# CA10E — Progress across fuel budgets

**Assigned to Claude Code.** Start from main containing #451. Follow the [shared checks and handoff](STREAMS.md#agda-after-the-joint-review) and read the [independent review](REVIEW-AGDA-THROUGH-451.md). No other new thread is a prerequisite.

What does a larger budget preserve for the current finite-tree provider? Work from [Runtime](../agda/src/Kics/Runtime.agda) and [CA8](reports/REPORT-CA8.md) without importing a new certificate.

1. For any initial decisions and tree, fuel n ≤ m and value v, send every position of v at n to a position at m. Prove the two `sound` images agree as derivations. Derive injectivity via `find-sound`. Prove identity and composition pointwise using the fixed reader. Account for already decided choices at zero fuel.
2. Show exhaustion persists and the ordered answers then stabilise. Use `height` and `exhausts` for a sufficient budget. Distinguish a sufficient bound from the minimum. Transfer the position result through a fixed source translation, including for the generated family. List the premises needed for another scheduler.
3. Exhibit the failure of prefix extension. A fresh split with a fresh two-answer left subtree and a right leaf can give [2] then [0,1,2]. Test repeated equal results with different derivations. Give a small countermodel to inferring eventual exhaustion from per-budget soundness and exactness on exhaustion, and to inferring labelled inclusion from nondecreasing counts alone.

Return reusable lemmas with no changes to the result record. Scope the conclusion to this fuel policy on finite trees. Do not infer fairness of an unbounded search.

Submit one PR with `doc/reports/REPORT-CA10E.md` and `doc/trace/CA10E.md`. Include a minimal replay, negative controls, limitations and a recommendation.
