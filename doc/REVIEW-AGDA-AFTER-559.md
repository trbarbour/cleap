# Agda after #559 — what can we combine safely?

25 December 2026 UTC · [Reviewed tree](https://github.com/trbarbour/cleap/tree/699aec04658327f8d84dddf9de3a7309d8aee0c6) · [Previous review](REVIEW-AGDA-THROUGH-553.md) · [Claude Code briefs](TASK-AGDA-AFTER-559.md)

**Start two additional local proof studies if threads are free. Keep the submission queue unchanged.** The best uses of spare capacity are to test whether compressed decisions preserve the identity of every released answer and whether a cache can safely depend on just the choices a bounded run inspected. Both have small counterexamples to plausible shortcuts. Neither needs a pending branch or the [CA15 investigations](TASK-AGDA-CLP.md).

## What has changed

All nine CA13 studies and CAF5 are now in main. I compared the ten landed reports with the ten revisions cited in the previous review. All ten texts agree exactly. This changes what we can import and test together. It supplies no second independent replication. At this snapshot I found no CA14 report or PR on GitHub. The [CA14 instructions](TASK-AGDA-AFTER-528.md#when-to-start) explicitly park work locally. Ask the coordinator to check local ownership before assigning anything. Do not infer either completion or inactivity from the absence of a PR.

Ten repository PRs were open at inspection. The three Agda PRs were one dependent sequence. These are the heads and CI states I sampled, not release authorisations.

| PR | Reviewed change | Head | CI at sampling |
| --- | --- | --- | --- |
| [#550](https://github.com/trbarbour/cleap/pull/550) | [Answer interface](https://github.com/trbarbour/cleap/blob/fa760ef6330072d8e73508eb3ae1d5a040fcf6d5/agda/scripts/check.sh) | `fa760ef633` | [running](https://github.com/trbarbour/cleap/actions/runs/51714259915) |
| [#551](https://github.com/trbarbour/cleap/pull/551) | [Audit inventory](https://github.com/trbarbour/cleap/blob/3be7cf6d2031a25c9861b34af81c736fed7c59b1/agda/caf3/inventory/CA11F.tsv) | `3be7cf6d20` | [success](https://github.com/trbarbour/cleap/actions/runs/51684952296) |
| [#553](https://github.com/trbarbour/cleap/pull/553) | [Engine selection](https://github.com/trbarbour/cleap/blob/1359a9358964597cfa61ef8d17dd05e0bafd7bf1/agda/clients/CA11J/Engines.agda) | `1359a93589` | [success](https://github.com/trbarbour/cleap/actions/runs/51684953531) |

I inspected the sources, reports, checker and run records and ran a separate finite model below. I did not rerun Agda, reproduce timing or inspect private local worktrees.

## 1. Finish the shared changes in sequence

1. **#550.** Accept the separation once the selected tree passes. The import check on CA11A.Report reaches through CA9C.Lists and tries an allowed import and a planted Runtime dependency. Keep both controls. A client that merely reads an answer should not need the search implementation. A check on this root establishes the boundary for its closure. Extend it when a second public consumer is promoted.
2. **#551.** Keep the CA11F.Program move and its explicit support classification. The inventory was prepared on an earlier tree. Require a reconciliation against current main before activating any job. In particular [CA13A](reports/REPORT-CA13A.md) identifies Demands as support using Strict. An old count of Strict users cannot be a new allowlist. Check each newly landed measurement module by role and keep all core closures free of support. [CAF5](reports/REPORT-CAF5.md) remains useful for the whole-push comparison and missing-history controls. Retain the checks on the actual event base. Run the gate locally on the reconciled tree before proposing activation separately.
3. **#553.** Accept the explicit choice of engine with the strict list reference. Its `trie` is still the bitwise CA10D store. [CA11C](../agda/clients/CA11C/Compressed.agda) already has separate compressed searches with both joins. Add a distinct selector later with the CA11J owner. Extend the proof and compiled controls without changing what existing benchmark names mean. The CA16A stream experiment below never edits that selector.

A green run for the older #551 or #553 cannot certify their refresh onto #550. Select one branch at a time. The original stack, activation, shared generator changes and any runtime default change stay outside the new work.

## 2. How strong is the agreement?

| Replacement | What the landed evidence gives | What a client could still distinguish |
| --- | --- | --- |
| Walked stream for list output | [CA13A.Agreement](../agda/clients/CA13A/Agreement.agda) relates answers, fold and terminal status to search. | When a marker is inspected, work before a yield and retained memory |
| Compressed state for list decisions | [CA13B.Simulation](../agda/clients/CA13B/Simulation.agda) relates resume, collect, phase and pending counts. | A proof naming which of two equal answers was delivered at a particular position |
| Reusing a cached subcomputation | [CA13I.Replay](../agda/clients/CA13I/Replay.agda) lets the caller replay decisions with spare fuel and continue. | Which keys were actually necessary to justify this reuse |
| Boolean result for a list inspection | [CA13G.Boundary](../agda/clients/CA13G/Boundary.agda) accounts for a result by summing over routes. | The choice history or price of a particular route when continuing |

### A stream for consumption, a machine for interruption

Retain the strict default. Offer the walked stream to a client doing a one-pass fold. The important feature of [walk](../agda/clients/CA13A/Stream.agda) is the status passed to the continuation. A cut in a left child still allows a right success. A compressed walk should be compared at **every incoming status and continuation**, including a nonempty tail, before specialising to an empty initial state. Equality of decoded results alone says little about retention. Keep the earlier adverse left-chain case in any later performance comparison. Do not generalise that benchmark into a space bound.

Use the machine for a quota on transitions. CA13B's `collect-alike` gives both equal chunks and related successor states, exactly what is needed for induction on a sequence mixing arbitrary resumes and collects. CA13C's [accounting theorem](../agda/clients/CA13C/Delivery.agda) explains what remains after each release. Its [ghost history](../agda/clients/CA13C/Ghost.agda) names a particular derivation. Those facts can now be composed by running the proof-only list machine beside the compressed one.

A critical distinction is visible in [CA13C.Source](../agda/clients/CA13C/Source.agda). `two-zeros` delivers the same pair in two chunks. Exchanging the two names passes every value-list comparison. Transport the ordered positions using the step simulation, prove erasure at each release and check agreement with the actual branch taken. Merely assigning canonical labels after collecting equal values could conceal a branch swap. `exactly-once` requires settlement and an affordable derivation. `source-once` for every source derivation additionally requires exhaustion. Retain these hypotheses. CA14B remains the owner of the interactive client loop.

### A smaller cache key to try

[CA13I.Keys](../agda/clients/CA13I/Keys.agda) inspects both arms syntactically. Suppose the incoming state already decides the root left. No choice confined to the right arm affects this run. Can the result itself carry a smaller list of required lookups?

Collect the keys actually queried in a **complete run at fixed fuel**, including misses. Test the other incoming state for the same initial lookup on each collected key. At an open choice with zero fuel, recording the miss is essential. Take a choice between 0 and 1 at fuel zero. An open root returns no answers and cut. A root already decided left returns 0 and exhaustion. Neither success-only logging nor logging only positive incoming lookups is safe. Retain tree identity and fuel in either design.

I checked the conjecture independently on all ordered trees of height at most two with leaves failure, 0 and 1, and two possible choice keys. There are 3 leaves, 21 trees through height one and 885 through height two. Each incoming key is open, left or right. At fuels 0, 1 and 2 this gives 885 × 9 × 9 × 3 = 215,055 ordered comparisons.

| Check | Comparisons |
| --- | ---: |
| Agreement on the first run's queried keys | 51,435 |
| Of those, rejected by demanding agreement on every syntactic key | 11,340 |
| Different ordered traces or status among the 51,435 | 0 |
| Incorrect acceptances when dropping every initially open key from the queried set | 40,544 |

To reproduce, visit the selected child at no cost on a hit. On a miss record the key even at a cut, otherwise extend each child separately and spend one. Union the queried sets, concatenate successful traces left first and propagate either cut. Compare each success by value, remaining fuel and newest-first list of newly made decisions. Compare status even with no answers. Test the second state using only the first run's requirements. These are exhaustive small cases under that model, neither an Agda theorem nor a workload hit-rate estimate. A prefix of a lazy computation could miss future dependencies. Keep the cache experiment local.

## 3. Other decisions from the landed reports

**Payment.** Accept [CA13D](../agda/clients/CA13D/Tied.agda) for the tied two-denomination observation. `every-search` ranges over CA10J's stores and joins. It does not quantify over every future engine. The direct span gives the ordered affordable payments. Even a proof of no solutions leaves reference exhaustion to the separate fuel test. Retain the [CA14D and F briefs](TASK-AGDA-AFTER-528.md#ca14d) on their original inputs. For a future compressed engine compose its own search agreement with `change-interval` before advertising the same result.

**Generator.** Keep [CA13E](reports/REPORT-CA13E.md)'s maximal region relative to the recursive call's reserved subtree. Use the conservative rule when it applies. Keep the smaller explicit proof for valid exceptions. Delay a public subterm producer until the source, environment and callee evidence are checked. One correction to the previous review and [CA13F report](reports/REPORT-CA13F.md) matters for migration. [Binders](../agda/clients/CA13F/Binders.agda) actually certifies **six** named declarations, each with a handwritten term check and observed examples. Preserve ignoring, asking, unread, drawn, renamed and inside. The distinction between ignoring and asking exposes a well-typed shift that makes a failing argument demanded. Keep all six in discovery even if the examples move.

**Lists.** [CA13G](reports/REPORT-CA13G.md) supports constructor, head and prefix observations and describes how to combine two observations on a shared list. Use its route construction for a short-circuiting client. For a test of whether a zero occurs, the same true answer can come from a zero at the first position or a positive head and a zero later. A later observer can distinguish them. Test the continuation before proposing generated list support.

**Constraints.** Keep [CA13H](NOTE-CA13H.md) and [CA15](TASK-AGDA-CLP.md) on their existing track. The dynamic dependencies above are requirements for reusing a particular bounded computation. They do not describe all solutions of a constraint system. No change to the logical fragment or its foundational assumptions follows.

## 4. Start local work without growing the live queue

The CA13 and CAF5 part of the [earlier checkpoint](TASK-AGDA-AFTER-528.md#when-to-start) has cleared. The stack part had not cleared at inspection. Keep CA14 owners and their submission rules. This review creates a **separate allowance of two local CA16 or CAF6 branches**, including parked work. No new PR from this allowance while the shared sequence is pending. Start B and C first if otherwise idle. A and D are independent alternatives. E and CAF6 are reserves. The [briefs](TASK-AGDA-AFTER-559.md) specify the release conditions.

The new cross-stream evidence supports separating local work from publication. [I34](https://github.com/trbarbour/cleap/blob/9ebbcdd24f5520d5f7ac1f1df929f876ef4468ab/doc/reports/REPORT-I34.md) reports median selection falling from 88 to 19 seconds on a small sample using #530 and the #558 branch. Its earlier generated-list conflict penalty is specific to that work. It cannot be charged to every Agda proof PR. Nor does faster selection remove the cost of rechecking the combined Agda tree. [I35](https://github.com/trbarbour/cleap/blob/05bdee17efebf3523ecbbf6097ce327468ed9f58/doc/reports/REPORT-I35.md) models batching but leaves hosted atomicity open. Retain serial integration. No pilot or hosted rehearsal is part of this dispatch.

A distinct cost is visible in [check.sh](../agda/scripts/check.sh). It sorts group names and alternates directories across two study jobs. Inserting a name before existing groups changes the assignment of every following group. Each group checks imports of other client groups in its own copy. Disjoint paths prevent edit collisions, yet a later check can still get slower. CAF6 should measure this before anyone changes job allocation. Preserve discovery and refusal coverage in every comparison.

Keep compatible-core proofs, audit classes, strict reference, production pins and external communication policy unchanged. The practical objective is one client that can change representation and still account for every occurrence it reports.
