# Agda design review during the #502 queue

24 December 2026 · [Reviewed main at #500](https://github.com/trbarbour/cleap/tree/fc3044219e04c35b14e88c5f5226a5a1c39301d9) · [Previous review](REVIEW-AGDA-THROUGH-488.md) · [Independent assignments](TASK-AGDA-PARALLEL-502.md)

**Keep depth first as the reference. Preserve a strict comparator before changing evaluation. Give clients an explicit way to request evidence about remaining answers.** The strongest new application result is exact replay of a bounded payment query by an arithmetic solver, subject to one small but essential bridge to the generated code. The largest outstanding correctness risk is that both translations can make the same binding error. Fix the test coverage before extending the generator.

Continue with the compatible core and the existing pins. The studies demonstrate constructive representation changes and useful compiled programs. They do not establish production readiness, or a need for new Cubical axioms, erased clients or compiler work. No change to Lean, the integration procedure or the policy on external communication follows.

## Evidence and scope

At the baseline, CA11A and C–I, CAF3 and CAF4 have landed. The extraction, runtime migration and audit activation proposals are separate from those experimental files. The live [pilot script](../agda/scripts/check.sh) still has seven parts. The following ten PRs were open when sampled. Read the reports at these revisions. Passing runs apply to their tested combinations. A refreshed PR or a new union of these changes needs its own checks.

| Report | PR | Reviewed head | CI observed |
| --- | --- | --- | --- |
| [CA11B](https://github.com/trbarbour/cleap/blob/07b11079862e6c3e44611611599851de98b1366e/doc/reports/REPORT-CA11B.md) | [#503](https://github.com/trbarbour/cleap/pull/503) | [`07b110798`](https://github.com/trbarbour/cleap/tree/07b11079862e6c3e44611611599851de98b1366e) | [success](https://github.com/trbarbour/cleap/actions/runs/51626367778) |
| [CA12C](https://github.com/trbarbour/cleap/blob/3870768aab8e7fa1f8337439c850d93bb760e26b/doc/reports/REPORT-CA12C.md) | [#505](https://github.com/trbarbour/cleap/pull/505) | [`3870768aa`](https://github.com/trbarbour/cleap/tree/3870768aab8e7fa1f8337439c850d93bb760e26b) | [success](https://github.com/trbarbour/cleap/actions/runs/51628768860) |
| [CA12B](https://github.com/trbarbour/cleap/blob/029960abcb2fff684e1869d4a17b91feb34bf541/doc/reports/REPORT-CA12B.md) | [#508](https://github.com/trbarbour/cleap/pull/508) | [`029960abc`](https://github.com/trbarbour/cleap/tree/029960abcb2fff684e1869d4a17b91feb34bf541) | [success](https://github.com/trbarbour/cleap/actions/runs/51630667858) |
| [CA12A](https://github.com/trbarbour/cleap/blob/52883f12fd345aea48babd91482c57d82a9123e9/doc/reports/REPORT-CA12A.md) | [#509](https://github.com/trbarbour/cleap/pull/509) | [`52883f12f`](https://github.com/trbarbour/cleap/tree/52883f12fd345aea48babd91482c57d82a9123e9) | [success](https://github.com/trbarbour/cleap/actions/runs/51631036797) |
| [CA12D](https://github.com/trbarbour/cleap/blob/6ed7655348a94efbdc18d4aea16ef5e5a13f53e3/doc/reports/REPORT-CA12D.md) | [#511](https://github.com/trbarbour/cleap/pull/511) | [`6ed765534`](https://github.com/trbarbour/cleap/tree/6ed7655348a94efbdc18d4aea16ef5e5a13f53e3) | [success](https://github.com/trbarbour/cleap/actions/runs/51631190837) |
| [CA12G](https://github.com/trbarbour/cleap/blob/531a1f9b7c295cd0d2c19f18dd0a929bd826d5be/doc/reports/REPORT-CA12G.md) | [#515](https://github.com/trbarbour/cleap/pull/515) | [`531a1f9b7`](https://github.com/trbarbour/cleap/tree/531a1f9b7c295cd0d2c19f18dd0a929bd826d5be) | [success](https://github.com/trbarbour/cleap/actions/runs/51632825562) |
| [CA12I](https://github.com/trbarbour/cleap/blob/a6b692ca637a83b733581f12782b08ece585af83/doc/reports/REPORT-CA12I.md) | [#516](https://github.com/trbarbour/cleap/pull/516) | [`a6b692ca6`](https://github.com/trbarbour/cleap/tree/a6b692ca637a83b733581f12782b08ece585af83) | [success](https://github.com/trbarbour/cleap/actions/runs/51632899589) |
| [CA12E](https://github.com/trbarbour/cleap/blob/807f77b8c15555601e82f567ffa2e2a60474c3aa/doc/reports/REPORT-CA12E.md) | [#519](https://github.com/trbarbour/cleap/pull/519) | [`807f77b8c`](https://github.com/trbarbour/cleap/tree/807f77b8c15555601e82f567ffa2e2a60474c3aa) | [success](https://github.com/trbarbour/cleap/actions/runs/51634003621) |
| [CA12F](https://github.com/trbarbour/cleap/blob/49ee5310f5fd90acdd223b390a6b99a1e9a74c0f/doc/reports/REPORT-CA12F.md) | [#520](https://github.com/trbarbour/cleap/pull/520) | [`49ee5310f`](https://github.com/trbarbour/cleap/tree/49ee5310f5fd90acdd223b390a6b99a1e9a74c0f) | [success](https://github.com/trbarbour/cleap/actions/runs/51634595798) |
| [CA12H](https://github.com/trbarbour/cleap/blob/05b7e72eae8765afda42c05b85973dafb8b0bb30/doc/reports/REPORT-CA12H.md) | [#523](https://github.com/trbarbour/cleap/pull/523) | [`05b7e72ea`](https://github.com/trbarbour/cleap/tree/05b7e72eae8765afda42c05b85973dafb8b0bb30) | [success](https://github.com/trbarbour/cleap/actions/runs/51637033626) |

I examined those reports, traces, selected Agda modules, trial patches and measurements against landed code. I recomputed timing medians for 180 CA11B, 156 CA12I and five CA12E groups, checking one entry per round 1–7 in each (2,387 observations). I also tested the payment calculation below independently. I did not run Nix, Agda, GHC or the standalone mutation suites. A green workflow does not replay all the experiments.

## 1. Which question is the client asking?

**CA12A.** Accept price ordering as an optional finite scheduler after integration. `divided`, `waiting-price`, the labelled bijection and the separate status proof are the important deliverables. Growing fuel can now preserve a prefix because ties are stable and every new occurrence costs more. This is stronger than the reference subsequence result. The [layer implementation](https://github.com/trbarbour/cleap/blob/52883f12fd345aea48babd91482c57d82a9123e9/agda/clients/CA12A/Layers.agda) has already crossed an open choice in each deferred child. Its `resume g` raises the budget by **g+1**. Expose an explicit zero-increment identity at the client boundary, or name the positive increment in the type. Test zero, one, two increments and composition.

Keep this operation separate from [CA11F.resume](../agda/clients/CA11F/Machine.agda), which spends a transition quota at fixed path fuel. It cannot restore a dropped branch. Conversely one layer can require arbitrarily many transitions. A complete binary tree of height h can place 2^h items in a layer. The claimed work comparison counts nodes. It omits decisions, copying and retention. Require a compiled width and first-result study before choosing this scheduler for a client.

**CA12B. Yes, report that no success remains when there is evidence.** Keep the operational status unchanged. [Diagnosis](https://github.com/trbarbour/cleap/blob/029960abcb2fff684e1869d4a17b91feb34bf541/agda/clients/CA12B/Diagnosis.agda) is a specification and an excellent test oracle. Its traversal can cost the very work a budget was intended to avoid. An ordinary result should not force it.

| Available evidence | Permitted answer |
| --- | --- |
| A position with a source reader | This occurrence exists, even at a pause or cut. |
| A cut and no further evidence | A missing value is unknown. |
| A cut and proof that the residual contains no successful derivation | The listing is complete for this observation. The search still cut. |
| A proof excluding a particular value | That value is absent. Other answers may remain. |
| Exhaustion and the existing certificate | All occurrences are accounted for. |

Use an optional proof beside [Answers](../agda/clients/CA10A/Answers.agda). For every value and source derivation give a returned position that reads back to it. The existing injection proves pointwise uniqueness and the other inverse law. This covers a nonempty complete cut without manufacturing exhaustion. An empty complete cut refutes the existence of a solution. A single missed expensive occurrence can be another copy of an already returned value.

After A and B land, use A's partition to convert a refutation for each deferred child into this coverage proof and conversely. Test a nonempty frontier of failures, a hidden duplicate and an empty frontier. Demand the proof only on request. Keep `need` as the terminal bound, including paths to failure.

**CA12C.** Use the threaded equation for ordinary sequencing and the overlap equation for compatible restarts. The latter counts distinct newly decided keys relative to the same initial state. Retain derivations and the compatibility witness. A cache keyed only by intermediate value and scalar price loses the overlap information. For three pieces deciding the same initially open bit, three separate prices total three, the joint price is one, and subtracting all three pairwise overlaps would give zero. Accumulate a union or charge each key only on first use. No parallel performance conclusion follows from the equality. Preserve the separate treatment of unsuccessful paths.

## 2. Solver and faithful replay

**CA12D.** Accept the two interfaces. A solver may refute a query at once. A replay must preserve the requested list, order and status. No timing claim follows from the allocation table. The [new reference](https://github.com/trbarbour/cleap/blob/6ed7655348a94efbdc18d4aea16ef5e5a13f53e3/agda/clients/CA12D/Replay.agda) uses the same two walks as [CA11H.Closed](../agda/clients/CA11H/Closed.agda). Close this gap in a downstream module once D lands.

1. For every t, x, y prove that H's `only-if t (x + (y + y)) (single (x , y))` agrees with D's Boolean test. Check both directions of equality, addition order and the definition of twice.
2. Lift pointwise agreement through each walk by induction. Use a congruence lemma for continuations, avoiding function extensionality. Compose H's `closed tied`, that bridge and D's `same-outcome`. Obtain agreement at every fuel, then reindex [H's certificate](../agda/clients/CA11H/Engines.agda) and check its position reader. Keep D's independent arithmetic specification.
3. Require failure of the same bridge on the redrawn guard and [lenient subtraction](../agda/clients/CA11H/Lenient.agda). A correct translation can still implement the wrong relation. Scope the result to full observation. A pair of failing fields can already have a visible pair constructor.

**Independent calculation.** Enumerating t from 0 through b+2c+1, b,c from 0 through 6 and fuel from 0 through b+c+1 gives 4,900 requests. I counted 925 cuts with a complete nonempty answer list and 385 cuts with no solution. The five named requests add one of each, reproducing 926 and 386. I used descending x,y loops, x+2y=t, and summed the two individual draw prices. I classified exhaustion separately by fuel ≥ b+c.

There is a useful next optimisation. For a positive denomination q and solutions in ascending y order, x=t−qy. Write the cost without natural subtraction as

**price + t = b + c + (q−1)y + [x>0] + [y>0].**

Between consecutive solutions the linear term increases by q−1, the first indicator can fall by at most one, and the last cannot decrease. Thus for q≥2 the prices are nondecreasing. Stop at the first unaffordable solution. Equal prices must all be admitted at the threshold. I tested b,c ≤ 12, q from 1 through 6 and t through b+qc+1. There were no decreases for q≥2 and 726 adjacent ties at q=2. With q=1, b=1, c=2 and t=2 the first solution (1,1) costs three and (0,2) costs two. At fuel two early stopping would lose the only affordable solution. This calculation is independent of the submitted theorem.

## 3. Evaluation and storage

**CA11B.** Take the strict reference first. Defer the runtime switch until the comparison covers all current consumers and Tim accepts the space tradeoff. A waiting join wins decisively on some demands. It can also leave a tree of deferred status computations alive. From the [raw samples](https://github.com/trbarbour/cleap/blob/07b11079862e6c3e44611611599851de98b1366e/agda/ca11b/recorded/samples.csv), list-store medians in milliseconds are as follows.

| Consumer | Strict | Waiting |
| --- | ---: | ---: |
| Status, cheap left cut | 84.3 | 4.9 |
| Status, same cut on the right | 86.6 | 50.1 |
| First answer early | 86.3 | 4.1 |
| First answer late | 62.3 | 49.6 |
| Full branching tree, values then status | 338.5 | 386.0 |

The last timing difference is below the report's confidence threshold. The separate reported live-data result there, 34.4 versus 67.5 MB at 2^18 leaves, matters more. Preserve the actual collection counts and repeat the space test. An answer stream ending in status is a good experiment for a client consuming both in that order. It may be poor for a client asking only for status at a left cut. Keep that path separate.

**The proposed freeze is necessary but incomplete on the current tree.** [Patch 1](https://github.com/trbarbour/cleap/blob/07b11079862e6c3e44611611599851de98b1366e/agda/ca11b/1-freeze.patch) redirects CA10J's strict cases. Check these other paths before patch 2.

* [CA11C.Main](../agda/ca11c/Main.agda) goes through CA10J for the old stores but directly to [compressed search](../agda/clients/CA11C/Compressed.agda) for the strict compressed case. That implementation calls Runtime.join. The comparison would silently mix joins.
* [CA11F.Program](../agda/ca11f/Program.agda) calls Runtime.search for `s` and postponed search for `w`. After the switch both would wait.
* If CA12I is retained, [its strict cases](https://github.com/trbarbour/cleap/blob/a6b692ca637a83b733581f12782b08ece585af83/agda/clients/CA12I/Descent.agda) also use Runtime.join directly or through CA10D. Rebind or explicitly archive their measurement scripts at the tested commit.

Run demand probes on each claimed strict route before and after a disposable replacement. A test of printed results alone cannot detect this change. Keep the historical scripts replayable by revision. The two patches touch shared code and must be integrated by one owner, separately from the CA11A extraction.

**CA12I.** Close the shared-path experiment for the plain trie. In [its timings](https://github.com/trbarbour/cleap/blob/a6b692ca637a83b733581f12782b08ece585af83/agda/ca12i/recorded/samples.csv), I compared path reuse with landed inserts for 26 requests under each join. Path reuse took over 1.30 times the original median in 12 of 52 comparisons, and under 0.70 times in none. The sparse 100,000-call case took 77.6 versus 40.3 ms under the strict join. The proof about filling the path and the hit's return traversal explain why one descent need not save work. This says little about compressed edges. Do not schedule a second optimisation until there is a measured need. Keep the compressed store selectable.

## 4. Source and proof generation

**CA12H first.** Both [Lift](../agda/src/Kics/Lift.agda) and [Reify](../agda/src/Link/Reify.agda) call `expandBinds`. A registry recheck can agree with the same error twice. The injected fault demonstrates a missing discriminator in the old suite. It does not show the shipped generator currently misbinds. Retain the [nested outer and inner pair of tests](https://github.com/trbarbour/cleap/blob/05b7e72eae8765afda42c05b85973dafb8b0bb30/agda/clients/CA12H/Programs.agda) and compare hand-written source, binder depth and occurrence site. A tie on the answer bag cannot discharge those obligations. Add a shared example when the generator owner next changes it, retaining private tests meanwhile. Include an expected term for each new binder form. Explain the difference between ordinary let expansion and an explicit shared draw in client documentation. No second parser is warranted yet.

**CA12E and F.** Adopt the proof rules before merging producers. A quiet translation has an empty allocation region. It can still force choices supplied as arguments. An arity-indexed spine should retain callee separation, sibling separation and argument order, allowing intentional sharing through a variable. Keep the old special cases as wrappers until downstream consumers have migrated. The theorem is generic. The experimental producer's observed 96/97 boundary is a depth limit in one family. Test the limit explicitly.

On a copy after both are reviewed, try the guard helpers and three-input call in [CA11H](../agda/clients/CA11H/Workload.agda). Check an ignored failure, allocating callee, stale link, shifted recursive argument and supply collision. Keep one traversal and independently fixed statements. The [seven-round records](https://github.com/trbarbour/cleap/blob/807f77b8c15555601e82f567ffa2e2a60474c3aa/agda/ca12e/recorded/samples.csv) give medians of 1.436 s for imports, 1.532 and 1.418 for named hand and derived proofs, 3.324 and 5.313 for the registry variants. This justifies investigating duplicate validation. **Do not drop the registry check based on goal shape alone.** Permit a low-level producer for an independently fixed term pair. A public claim about a named declaration still needs the current validated association. Test two mutually consistent wrong names and a stale caller. Keep the public checked entry until that distinction is enforced.

**CA12G.** Keep the local rule. Demanding a matched pair's constructor is observable even when the arm ignores both fields. The [correspondence](https://github.com/trbarbour/cleap/blob/531a1f9b7c295cd0d2c19f18dd0a929bd826d5be/agda/clients/CA12G/Correspond.agda) preserves final lookup information. A bag bijection alone cannot recover the order of choices. Use a real guard as the adoption test and require the [narrowing](../agda/src/Meaning/Narrow.agda) clause, one occurrence under a binder, independently checked field indices and controls distinguishing a failed pair from two failing fields. Preserve the current refusal until the full path through certification is tested.

## 5. Integration order and new work

1. Leave all open PRs with their owners. Before enabling the two-class check, resolve the [previously identified](REVIEW-AGDA-THROUGH-488.md) CA11F placement conflict. At this baseline the safe Program still sits outside the directories accepted by [gate.py](../agda/caf3/gate.py). Moving it requires updating its harness. Refresh the inventory against the actual selected tree. Landing CAF3 alone did not activate the job.
2. Keep source controls in place before generator consolidation. Stage interface extraction and the runtime changes independently. Check the changed dependency closures after each step. Reconcile the inventory after moves, including reasons for any removed or reclassified paths.
3. Join A with B, and D with the generated query, only after the relevant code lands. Check order, labels, status and separate evidence about remaining successes. Neither merge order nor agreement of one example proves the bridge.
4. [Dispatch the new independent assignments](TASK-AGDA-PARALLEL-502.md) on the fixed landed tree. Keep proof work running locally while CI drains. Reserve exclusive slots for timings, not for proofs. Prioritise useful counterexamples over growing the number of engines or opening many PRs at once.
