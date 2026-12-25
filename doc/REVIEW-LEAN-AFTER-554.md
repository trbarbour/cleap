# Lean after #554

[Reviewed main](https://github.com/trbarbour/cleap/tree/699aec04658327f8d84dddf9de3a7309d8aee0c6) · [Previous review](REVIEW-LEAN-AFTER-526.md) · [New local briefs](TASK-LEAN-AFTER-554.md)

**Start REP23, M28 and REP25 in spare worktrees.** Keep serial integration. There is enough landed code for useful independent work without creating another round of simultaneous submissions. Give existing reviews, repairs and the coordinator's selected build priority. Do not restart work merely because it has no visible PR.

## Evidence and ownership

The initial snapshot was `baf2167493`. The reviewed revision adds #559's [observation principles](ARCHITECTURE.md#solutions-witnesses-derivations-and-observations). Keep 4.36.0, L13, D29 and current production defaults. I inspected selected sources, reports and manifests and ran the offline experiments below. I did not rebuild Lean. The previous review assessed several heads that have since landed.

| Work | Finding and decision |
| --- | --- |
| M23–25, REP19 | Now on main. Use their theorems as experimental interfaces. No default solver change follows. |
| V32, V34 and production V33 | Keep the repaired name and body checks. V34 studied an earlier checker. V35 owns any current transparency reproduction. |
| I25, I30, I31 | Landed trials. Preserving shared bindings remains the most promising generator change. Require fallback and proof-profile evidence before adoption. Keep value-based site proofs ahead of a specialised walk. Test fixture reachability in isolation. |
| [REP17 #539](https://github.com/trbarbour/cleap/blob/c44411726ef62a3f8b12eae4e5e3f62dd6cc1cf8/doc/reports/REPORT-REP17.md), [REP18 #543](https://github.com/trbarbour/cleap/blob/8b5592e3e58bce01f24207e8dbca072188b670ee/doc/reports/REPORT-REP18.md), [REP16 #546](https://github.com/trbarbour/cleap/blob/4ec1d9ad10d84b56aff6a05f1edd6654e309c22a/doc/reports/REPORT-REP16.md) | Open at inspection. Preserve the four-query boundary until the fifth observer has its own premises. Keep fixed and universally quantified environments apart. Do not generalise minimality from the 23-test example. No new task imports these branches. |
| [#554 briefs](TASK-LEAN-AFTER-526.md) | M27 (#540), REP22 (#532) and I33 (#545) now have landed prerequisites. REP21 waits for #543. Reconcile local ownership before dispatch. I33 and I34 now have reports below. Check ownership of the remaining assignments locally. |
| [I35 #557](https://github.com/trbarbour/cleap/blob/05bdee17efebf3523ecbbf6097ce327468ed9f58/doc/reports/REPORT-I35.md) and [#558](https://github.com/trbarbour/cleap/pull/558) | Both inspected heads had successful CI. Treat them as proposals until integrated. The I34 measurements below cover use of #558 before merge. |

## What the Lean architecture now needs

The strongest implication of [CA13H](NOTE-CA13H.md) for Lean is a test of the **client interface**. A visible tuple can have many private extensions. An unused choice can have two total valuations while the evaluator follows one path. Two successful branches can also return the same tuple. An optimiser may preserve possible results and still change multiplicity, the next observable demand or an early round's status.

Take a residual pair (u,u) with u Boolean. Both coordinate projections are full. Replacing it with (u,v) for independent v leaves those projections unchanged. Restricting the second coordinate to true now permits a false first coordinate. Conversely, adding an unused private bit doubles total extensions without changing the pair relation. These two controls test opposite mistakes. Preserve the joint relation through subsequent constraints, and keep occurrence evidence separately wherever the client observes it. Do not require one representation to be canonical for both interfaces.

* [REP13](reports/REPORT-REP13.md) transports a whole search state under a bijection. [REP19](../Cleap/Bridge/REP19Label.lean) gives dropping equivalence for equal maps and matching atoms, and eventual witness transfer with an explicit budget. A renamed map need not be equal. The missing step is transport through store extraction and solver columns. Test that before identifying renamed states in a cache.
* Keep theorem statements separate for completed answers, a fixed amount of work and traces. Existence of a checked point does not imply the same point is selected first. A proof of equality of answer sets cannot justify a claim about an exhaustive flag. A universal property should say which continuations separate answers and what equality of observations means.
* The new Lean work uses landed Lean definitions. CA15 can compare examples afterwards. Neither host should await the other or import its conclusions.

## Arithmetic evidence

I repeated the key join from #554 on landed [M17 inputs](../scripts/m17/outcomes.tsv), [M21 points](../scripts/m21/points.tsv) and [M23 derivations](../scripts/m23/derivations.tsv). Select M17 values other than `any` excluding status `no result`, M21 fourth field `found` and M23 second field other than `any`. By (system, value), 852 exclusions and 48 points give 900 distinct keys with zero missing inputs. This is a consistency check of recorded evidence, not a new completeness theorem.

I also followed each final reference backwards through line references in the rule before each equals sign. All 1,469 records used every listed line syntactically. Simple dead-line removal offers no savings on this sample. A better question is which **requests** one proof can answer.

[M23](../Cleap/Bridge/M23Round.lean) already has `guards_of_value` when all references stay below the value rows. A proof using a value equation might still work on a range if constants are recomputed. Require a fresh check at every claimed value or a proved uniform condition. [M25](../Cleap/Bridge/M25Box.lean) shows the limit of bounding all coordinates. An unbounded private coordinate need not prevent a finite visible projection. Try eliminating that coordinate with a proved extension criterion. Keep [M21's](../Cleap/Bridge/M21Point.lean) replay on the original term. M27 owns the separate question of combining M24 early return with M22 pivoting.

## Test coverage and queue cost

**[I33 #560](https://github.com/trbarbour/cleap/blob/577b328d5e3e2e46ffd514c01e5955a4429a8dca/doc/reports/REPORT-I33.md).** Recommend the fifth rule as a small separate adoption decision for Tim. The [patch](https://github.com/trbarbour/cleap/blob/577b328d5e3e2e46ffd514c01e5955a4429a8dca/scripts/i33/rule.patch) uses the existing import graph and checks stale or unjustified exceptions. Include bridge roots or a legitimate import path could be missed. Preserve the two documented exceptions. Retain the coverage check on the test root. All 13 import comparisons agreeing with Lean is compatible with only 10 correct classifications. A new independent build root or script-only fixture needs explicit treatment. Check that dropping the aggregate root fails on a clean build and after a cached build. Reachability says nothing about the strength of a test.

**[I34 #561](https://github.com/trbarbour/cleap/blob/9ebbcdd24f5520d5f7ac1f1df929f876ef4468ab/doc/reports/REPORT-I34.md).** The report answers the queue question more directly than the raw arrival counts. Before optimisation a ready PR added about 3.2 seconds per selection plus 10.4 when its generated lists needed checking. Ten more waiting changes at one quarter conflicted therefore cost about 58 seconds per landing. With #530 and the reported use of #558, median selection fell from 88 to 19 seconds, against 454 seconds of front checks. The new estimated cost is about eight seconds per ten more changes, based on only ten choices. The median uses eight undisturbed landings. Do not infer zero marginal cost or a controlled causal comparison. Support #558 and stop tuning selection for now. Allow concurrent work and watch selected-job wait, refresh costs and busy-hour throughput instead of limiting queue length.

## Integration findings

**#558.** Support the [per-main inventory cache](https://github.com/trbarbour/cleap/blob/1798deec50fa3cd5248bac1cba412e59645a82d8/scripts/integrate.py) subject to the current checks. Reusing a successful immutable list for the same main and tool removes repeated checkout and build work. Keep the head-specific conflict decision separate. Verify retry after failure, invalidation on tool or main change and process lifetime. The [early-build change](https://github.com/trbarbour/cleap/blob/1798deec50fa3cd5248bac1cba412e59645a82d8/scripts/early_build.py) publishes lookup time and result together, directly addressing the transient state seen on #554. Keep the timing control and add a deterministic intervening read if it recurs. Neither optimisation licenses accepting stale tests.

**I35.** Keep the serial rule. I support asking Tim for a staged disposable-repository rehearsal once its cost and permissions are explicit. No hosted run or change to protections is authorised here. Separate the protection question for single landings from adopting batches.

1. Eligibility matters. I8 admitted zero of 535 contemporaneous pairs. On the 45-change replay, serial median wait was 147 minutes (137 observed). Disjoint-file mixed batches of up to eight at five minutes gave 45 minutes and 23 runs. Four gave 51 minutes. Much of the opportunity comes from Agda and mixing streams. Do not project that rate onto a Lean-only backlog.
2. The proposed pilot is **four, zero wait, no common file, at least four ready**. In [replay.py](https://github.com/trbarbour/cleap/blob/05bdee17efebf3523ecbbf6097ce327468ed9f58/scripts/i35/replay.py), `under_failures` compares SERIAL with AUDIT, which also permits shared lists and stacks. The size/wait sweep likewise uses AUDIT. The reported 10% crossover does not establish a threshold for the pilot. The comparison conditions on landings common to both policies. Report failed, delayed and excluded work too. No replay row meets both service goals. I36 should measure the exact rule before choosing a pilot.
3. I ran [test_landing.py](https://github.com/trbarbour/cleap/blob/05bdee17efebf3523ecbbf6097ce327468ed9f58/scripts/i35/test_landing.py) locally with Python 3.12 and Git. All 33 cases passed. I then enumerated all 16 and 256 failure subsets for sizes four and eight using [the model](https://github.com/trbarbour/cleap/blob/05bdee17efebf3523ecbbf6097ce327468ed9f58/scripts/i35/model.py), simultaneous independent entries, zero wait, no retries, `fails_alone`, `drive` and `judge`. The final tree contained precisely the nonfailing entries in every case. Maximum candidate counts were 7 and 15. No live GitHub race was tested.

For a full balanced batch with independent persistent failure probability p per member, each internal group of k members adds two child runs exactly when at least one fails. Sum 2 × (1 − (1 − p)ᵏ) over internal groups and add the root run. Weighting the enumerated cases gives the following expected candidate counts.

| Size | 5% | 10% | 20% |
| --- | ---: | ---: | ---: |
| 4 | 1.761 | 2.448 | 3.621 |
| 8 | 3.195 | 5.035 | 7.906 |

Fewer tests can coexist with longer waits. A failed parent delays even good siblings, mixed builds can cost more and the second half must run on the new prefix. These counts exclude ordinary head and push jobs, conflicts and changing readiness.

**Decision for Tim.** Start any later rehearsal with sequential stale-base rejection and an identity subject to the real rules. Stop on a bypass. Before the proposed 200 races, review cost and what the test can distinguish. Even zero failures in 200 independent representative trials gives only a one-sided 95% upper bound near 1.49% for that experiment. Timing shifts may be correlated. A clean run cannot establish atomic enforcement. Require a defensible server-side guarantee or an explicitly justified exclusive-writer protocol, plus review and head freshness, before deployment. A post-write parent check detects an incident too late. Keep full member checks, individual attribution, rollback points and the single landing fallback. Decide acceptance of masked faults and untested intermediate history separately.
