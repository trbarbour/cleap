# I35 — Bounded batching with recursive subdivision

24 December 2026 · [Dispatch](STREAMS.md#i35-bounded-batching) · [Inspected main](https://github.com/trbarbour/cleap/tree/7069dccfc7a44600a8e137f720add364168e41e3) · [Integration plan §7](integration/PLAN.md) · [Checks](CHECKS.md)

**Question for Claude Code.** Can CLeaP pay for one full integration test per successful batch while retaining individual review and a single protected, verified transition of `main`? Establish feasibility, cost and failure behaviour before proposing adoption. A well-evidenced refusal is a useful result.

## Mandate and boundaries

Start now from the recorded revision in a separate worktree. One integration investigator owns new `scripts/i35/`, `doc/reports/REPORT-I35.md` and `doc/trace/I35.md`. Use local Git fixtures, read-only history, public documentation and a simulated GitHub adapter. Keep the prototype offline by construction. No production edits, live candidate, branch protection changes, credentials in logs, repository transfer, external messages or live queue commands. Submit the investigation itself by the ordinary single-PR route. A later hosted trial needs a separate decision from Tim.

Read [I8](TASK-I8.md), [its report](reports/REPORT-I8.md), [I11](TASK-I11.md), [I34](TASK-LEAN-AFTER-526.md#i34), [the queue review](REVIEW-LEAN-AFTER-526.md), [the coordinator rules](../CLAUDE.md), [integrator](../scripts/integrate.py) and [CI](../.github/workflows/ci.yml). Reuse pure logic or model it with parity tests. Do not invoke the old candidate command against GitHub, even for a dry run. I8 stays parked. I34 owns marginal queue cost. Share data formats, proceed without its results and keep unmerged changes out of the baseline.

## 1. Establish whether batches can form

I8 admitted zero of 46 consecutive pairs in its first sample and the plan records zero of 63 in the extended one. Reproduce or account for differences. Replaying that rule with a larger size limit alone cannot solve sparse eligibility.

* Replay recent mixed traffic including the rounds around #501 and #526. Recover readiness intervals from records where possible. Distinguish simultaneous eligibility from adjacent landings. Mark missing reviews, heads, times and unmerged work unknown. Report coverage, exclusions by reason and intersections, batch occupancy and singleton rate.
* Compare serial, exact I8 and a proposed alternative separately. Keep individual authorisation, review, current head, unresolved finding checks, order, dependency and overtaking rules. Reject drafts and blocked work. Preserve present per-PR gates in the baseline. Model cheaper preliminary checks only as an explicit policy alternative, listing every check moved and who would approve it.
* First isolate workflow, toolchain, audit policy, integration and near-root changes. Distinguish overlapping handwritten edits from independent additions to common test imports, registrations or generated inventories. On disposable copies try deterministic regeneration with per-head contribution checks, order permutations and independent review of any new glue. Require no dropped tests, duplicate names, changed pins or unreviewed conflict resolutions. Route uncertain cases singly. Quantify which relaxation buys useful occupancy.
* Compare Lean-only, Agda-only, mixed and documentation traffic. Preserve fast paths where faster. Derive checks from the full change set and require at least the union of applicable gates, including a change masked by a later edit. Reject unexpected cancellations or empty diffs. Never let a docs-only classification hide code.

## 2. Specify and implement the offline scheduler

Initial parameters for comparison are **8 PRs, 5 minutes, one active landing batch and one retry for a diagnosed transient failure**. Make them configurable. Validate bounds, including size one and zero wait. Use a fake clock in tests.

1. Start the deadline when the first eligible entry is ready. Close on size **or** deadline, whichever comes first. Later arrivals cannot extend it. Expired singletons proceed immediately when the integrator is free. Collect the next batch while CI runs, retaining original age through restart, withdrawal and subdivision. Separate fill delay from time behind other work. Never delay a ready full batch.
2. Freeze ordered membership. Record base SHA, PR numbers and exact head SHAs, eligibility and review evidence, dependency graph, policy and workflow versions. Build from the current base in order. Detect stale or inherited work, overlapping commits, textual conflicts and unexpected diff changes before CI. Do not silently resolve a semantic conflict. Keep a blocked dependency with its dependants out of any invalid subset.
3. Record candidate commit, tree, parent order, tested revision, check producer, run IDs and required verdicts. Distinguish a PR's synthetic test merge from its head and eventual merge commit. Specify which inputs depend on history, event, ref or metadata as well as file contents. Identical trees alone cannot justify reusing an arbitrary verdict. Preserve the distinction between cached Lake outputs, shadow builds and passing checks.
4. On green, revalidate the base, all heads, reviews, readiness, authorisation, checks and candidate immediately before the single landing operation. Invalidate stale work and replan. No sequential merges under a batch verdict. Confirm the resulting transition and reconcile each PR before the next landing. Follow existing post-merge checks and stop on a red main or uncertain state.
5. On a reproducible candidate failure split the ordered list at floor(n/2), with two nonempty halves. Resolve the older half first. Re-read main and rebuild the younger half against the actual landed prefix, excluding withdrawn and blocked dependencies. Never transplant a result from the previous base. Do not refill the halves with new arrivals. A failed singleton goes to its owner with base, logs and a minimal reproducer. A failure against a prefix can be an interaction. Do not label the author at fault or claim a minimal failing subset.
6. Classify cancellations, stale inputs, conflicts, missing checks, runner failures and product failures separately. Retry only a diagnosed transient on unchanged inputs within the bound. Pause on systemic outages or unknown infrastructure failures instead of multiplying jobs. A green retry does not establish that an unexplained failure was harmless. Keep a serial fallback and document its trigger.
7. Persist a journal keyed by base, ordered heads and attempt. Test crash recovery before and after every externally visible operation. Following a timeout, reconcile with authoritative state before retrying. No duplicate landing, lost change, double credit or cleanup of another owner's branch.

## 3. Resolve atomic landing on GitHub

**Atomic means one visible transition of the protected base from the recorded revision to the verified combined result, or no transition.** Distinguish this from PR metadata settling later. State whether untested intermediate commits are reachable in history, which revisions are valid rollback or bisect points, and whether the guarantee applies to every commit or only every published main tip. Identify any change to current policy.

Evaluate each path against the actual account, repository visibility, rulesets and available permissions. Use read-only evidence and label inaccessible settings unknown. Date and link the official documentation consulted.

| Path | What to establish |
| --- | --- |
| One aggregate candidate PR, following I8 | Merge exact original heads in order on a staging branch. Inspect the combined diff and require protected checks and approvals on the candidate. Investigate a single merge commit preserving ancestry, attribution and indirect merge status. Contrast squash and rebase. |
| GitHub native merge queue | Check eligibility, required events, routing and commit identity. Count actual builds, prefix tests and base updates. Compare failure removal and timeout semantics with recursive subdivision. |
| Local atomic reference model | Use a disposable local repository with an expected-old-base update as the specification. Explain which hosted guarantees would be needed to implement it. Direct pushes or bypass privileges are not a production solution. |

Start with GitHub's [merge endpoint](https://docs.github.com/en/rest/pulls/pulls#merge-a-pull-request), [indirect merges](https://docs.github.com/en/pull-requests/reference/pull-request-merges), [merge queue](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/configuring-pull-request-merges/managing-a-merge-queue) and [protected branches](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/managing-protected-branches/about-protected-branches).

* **Race at landing.** Inspect I8's `land_candidate`. The merge endpoint's expected head does not pin the base. A final read followed by an API call leaves a race. Post-merge inspection detects a wrong parent too late to prevent it. Inject a competing base update, a changed constituent head and a revoked review between validation and write. Specify what is enforced server-side, what depends on exclusive writers or frozen approvals, and which guarantees remain impossible. If no acceptable mechanism closes a required race, recommend no deployment.
* **Review and attribution.** Verify required reviews, stale dismissals, code owners, signed commits, linear history, required check sources, merge methods and token-triggered workflows. Indirectly closing a PR is not evidence its protections were applied. Map each original PR, author, approval and exact head to the candidate, CI and landing. Test moved or deleted branches, delayed GitHub status, timeouts and a PR that remains open. Never report merged solely because a PR closed.
* **Cost.** Native queue merge limits govern publication and do not by themselves collapse CI builds. Inspect the baseline workflow's events and the work needed for `merge_group`. Include candidate PR runs, constituent checks, shadow work, push jobs, duplicated audits and any post-landing tracking assumptions. Explain how the single integrator and per-change history would handle an aggregate merge.

Deliver a separate hosted rehearsal plan for a disposable, equivalently protected repository. List minimal permissions, test identities, observations needed to resolve each unknown, cleanup, rollback and stop rules. Distinguish simulated, documented and demonstrated guarantees. No live rehearsal in this task.

## 4. Acceptance tests and performance

Use deterministic fixtures, adversarial event schedules and small exhaustive cases. Assert that every published transition has matching evidence, every accepted change appears exactly once, and no failed or stale attempt authorises publication. Compare the serial reference on stable independent cases. For interactions compare invariants rather than assuming the same winners.

| Scenario | Required observation |
| --- | --- |
| Empty queue, deadline tie, ninth arrival, withdrawals, expired next batch and restart | No empty runs, timer reset, starvation or duplicate membership |
| Eight pass | One full candidate test and one base transition |
| Only F fails persistently in ABCDEFGH | Test ABCDEFGH, ABCD, EFGH, EF, E, F, GH in order. Land ABCD, E and GH on successive bases. Isolate F. |
| All eight fail independently | At most 15 candidate tests in a complete binary split with no retries or replans |
| A and B pass alone but fail together | After A lands, B must fail on the new base. Preserve the interaction evidence. |
| A fails alone but B masks it in combination | Demonstrate the limitation of tip-only testing. Identify non-waivable individual controls and the decision required from Tim. |
| Odd sizes, multiple failures, dependent siblings, stale green, conflicting generated imports, lost response, changed review and red main | Check order, gate coverage, invalidation, recovery and halt behaviour |

Count candidate tests separately from total workflow runs. For a fixed batch of n with no retries or membership changes justify the 2n−1 upper bound. Report extra work from invalidations separately. Compare sizes 1, 2, 4 and 8 and waits 0, 1, 5 and 10 minutes under sparse, bursty and saturated arrivals. Include clustered failures, adverse combinations, cold and warm caches and constrained runners. Compare against current serial integration with its real overlap and caching, using [merge-log](../scripts/merge-log.py) where applicable.

Report PRs landed per busy hour, runner minutes per PR, first and last delivery, median, p95 and worst ready-to-land wait, retries, extra reviews, invalidations and conflict repairs. Separate actual observations from modelled results. Give break-even ranges against failure rate and batch occupancy. Include I8's stop rule and existing service targets. Do not infer an eightfold speedup from one test.

## 5. Handoff to Tim

Supply source, fixtures, exact offline commands and results, reproducible inputs, a state-transition table, sample journal, trace to I8 B1–B10 and current checks, and a recommendation. Include one command to run the offline suite without credentials. Run applicable repository checks and report anything left to CI. Keep any suggested policy or workflow diff in the report only.

Decide separately whether to retain serial integration, authorise a hosted rehearsal or consider a later bounded pilot. State the smallest viable change, unresolved assumptions, thresholds for stopping and return to serial operation. Missing protection, an unverified transition or loss of attribution rules out adoption. If the safety case holds but few batches form or tail cost dominates, say so.
