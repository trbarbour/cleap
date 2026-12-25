# Lean after the ten assignments in #526

24 December 2026 · [Inspected main](https://github.com/trbarbour/cleap/tree/996a0f864889a10246d14cf66635b5794161bcb6) · [Earlier review](REVIEW-LEAN-DURING-501.md) · [Next briefs](TASK-LEAN-AFTER-526.md)

**Start two local studies and measure the cost of a longer queue.** All ten #526 assignments have PRs. At inspection 28 PRs were open across streams. The first priority remains responding to findings on existing branches. With spare capacity start I34 (queue cost) and M26 (positive evidence for set E). Neither needs an open branch or a CI run to start. REP12 subsequently landed in #522.

## What a user can rely on

CLeaP adds CLP to Lean. A user can introduce unknowns, share them, constrain them with arithmetic guards and ask for results. Functional logic programming describes how that fits with definitions, recursion and choice. Lead with both in that order. The [contradictory bounds](../Cleap/Bridge/M19Client.lean) show why the C in CLP matters. The [recursive client](../Cleap/Bridge/V5Client.lean) shows how the kernel checks generated claims.

Keep **working research prototype**. The independent source semantics, generated proofs, regression clients and audits make “working” important. A theorem for an admitted query does not certify the generator on every input. Coverage at a schedule does not decide emptiness at a finite cutoff. Before advertising a stable library, publish a supported fragment and refusal matrix, test an external client against a versioned interface, and document compatibility, migration and resource expectations. These are suggested release criteria.

On this main, [V33](reports/REPORT-V33.md) repaired the G3 exception in production. [M19](reports/REPORT-M19.md) through [M22](reports/REPORT-M22.md), [I28](reports/REPORT-I28.md), [REP11](reports/REPORT-REP11.md) and [REP13](reports/REPORT-REP13.md) through [REP15](reports/REPORT-REP15.md) supply landed experiments and theorems. Landing a trial does not switch the command to it. Keep 4.36.0, L13, D29, existing refusal boundaries and solver defaults.

## Evidence and queue

I read the reports, inspected selected definitions, proofs and replay code and compared the recorded data below. I did not rerun Lean. Each link pins the report or script inspected. CI is a snapshot for that head. Even a successful run may precede a conflicting landing. Treat open results as provisional, including when another open diff contains the same files.

| PR | Evidence | Head | CI at inspection |
| --- | --- | --- | --- |
| [#552](https://github.com/trbarbour/cleap/pull/552) | [V34](https://github.com/trbarbour/cleap/blob/ccdd12d414cdd32b1d294b487e804fa8b381ee24/doc/reports/REPORT-V34.md) | `ccdd12d41` | [success](https://github.com/trbarbour/cleap/actions/runs/51665809697) |
| [#546](https://github.com/trbarbour/cleap/pull/546) | [REP16](https://github.com/trbarbour/cleap/blob/c5840cab653b8c9171cbbfa735d72a6f22d2c1f2/doc/reports/REPORT-REP16.md) | `c5840cab6` | [success](https://github.com/trbarbour/cleap/actions/runs/51680159197) |
| [#545](https://github.com/trbarbour/cleap/pull/545) | [I30](https://github.com/trbarbour/cleap/blob/abed711deb2e61ef509ae055e597a87700a7cf10/doc/reports/REPORT-I30.md) | `abed711de` | [success](https://github.com/trbarbour/cleap/actions/runs/51662191105) |
| [#544](https://github.com/trbarbour/cleap/pull/544) | [I31](https://github.com/trbarbour/cleap/blob/99632edd64ab5103fc16c62bb08c4c96666b9d5b/doc/reports/REPORT-I31.md) | `99632edd6` | [success](https://github.com/trbarbour/cleap/actions/runs/51662073144) |
| [#543](https://github.com/trbarbour/cleap/pull/543) | [REP18](https://github.com/trbarbour/cleap/blob/0f339097cf61961c4d39715fefe18c986ec4ee3a/doc/reports/REPORT-REP18.md) | `0f339097c` | [success](https://github.com/trbarbour/cleap/actions/runs/51662997208) |
| [#541](https://github.com/trbarbour/cleap/pull/541) | [Store lookup](https://github.com/trbarbour/cleap/blob/10419424c1844a3ef43b08ecce9d251af6e678ec/scripts/store-artifact.py) | `10419424c` | [success](https://github.com/trbarbour/cleap/actions/runs/51657914121) |
| [#540](https://github.com/trbarbour/cleap/pull/540) | [M24](https://github.com/trbarbour/cleap/blob/f912ea6e85f3e66fadffe619deb1185f418ecb61/doc/reports/REPORT-M24.md) | `f912ea6e8` | [success](https://github.com/trbarbour/cleap/actions/runs/51657213710) |
| [#539](https://github.com/trbarbour/cleap/pull/539) | [REP17](https://github.com/trbarbour/cleap/blob/342c2666ee8df1518dd17dd2fa19369b4ac57f6d/doc/reports/REPORT-REP17.md) | `342c2666e` | [success](https://github.com/trbarbour/cleap/actions/runs/51660083413) |
| [#538](https://github.com/trbarbour/cleap/pull/538) | [M25](https://github.com/trbarbour/cleap/blob/257f0433d35eb4f658185e60e4ff0c1dc3705894/doc/reports/REPORT-M25.md) | `257f0433d` | [success](https://github.com/trbarbour/cleap/actions/runs/51657396385) |
| [#535](https://github.com/trbarbour/cleap/pull/535) | [M23](https://github.com/trbarbour/cleap/blob/aff3645cc4149236225ec84558f2e77f3efba45c/doc/reports/REPORT-M23.md) | `aff3645cc` | [success](https://github.com/trbarbour/cleap/actions/runs/51656429375) |
| [#532](https://github.com/trbarbour/cleap/pull/532) | [REP19](https://github.com/trbarbour/cleap/blob/525fd92843680bcc049c99b03f7ac5c6165ab837/doc/reports/REPORT-REP19.md) | `525fd9284` | [success](https://github.com/trbarbour/cleap/actions/runs/51660000593) |
| [#530](https://github.com/trbarbour/cleap/pull/530) | [Selection](https://github.com/trbarbour/cleap/blob/e06880577e4ff3787e525b2606f87c554092ad3b/scripts/integrate.py) | `e06880577` | [success](https://github.com/trbarbour/cleap/actions/runs/51655863608) |
| [#525](https://github.com/trbarbour/cleap/pull/525) | [I25](https://github.com/trbarbour/cleap/blob/67920a1e25f9c0ae70e1ff58a66baf9d9aba207f/doc/reports/REPORT-I25.md) | `67920a1e2` | [success](https://github.com/trbarbour/cleap/actions/runs/51675381288) |
| [#522](https://github.com/trbarbour/cleap/pull/522) | [REP12](https://github.com/trbarbour/cleap/blob/57ed171ca9dbc23c2802cecc596e8cbac92d314f/doc/reports/REPORT-REP12.md) | `57ed171ca` | [running](https://github.com/trbarbour/cleap/actions/runs/51684742164) |
| [#512](https://github.com/trbarbour/cleap/pull/512) | [V32](https://github.com/trbarbour/cleap/blob/6000b65a8a6f574e2791211d8c1ac0504ffbd735/doc/reports/REPORT-V32.md) | `6000b65a8` | [success](https://github.com/trbarbour/cleap/actions/runs/51654594331) |

Several changes touch the same test roots, audit inventory and generated imports. Independent mathematics does not give independent merges. Keep one integrator, refresh only its selection, inspect the actual delta against current main for inherited work, regenerate common outputs once there and check the combined tree. Leave Agda sequencing with its coordinator. Count both streams when allocating CI.

* **#530** looks worth taking through normal review. Checking only the choice and the older ready changes it passes depends on the current selection rule. Keep the exhaustive comparison test, reselect after refusals, and retain the final live check. Revisit that optimisation if priority rules change.
* **#541** is useful for this particular queue. Follow first parents only across changes the route classifier declares irrelevant to Lean. Stop on changed Lean inputs, uncertain history or a shallow boundary. Keep provenance checks and measure actual restore hits and build time. Neither improvement licenses reusing a previous verdict for a new code combination.

## Does a longer queue slow merges?

**Yes for the current readiness scan. The size of the remaining effect after #530 needs measurement.** With q ready entries, serial checking at c seconds per entry and other work b seconds per landing, a simple model is b + cq. Draining n ready entries once each then takes nb + cn(n+1)/2. Refreshing every branch after every landing would add another quadratic term in builds. The repository already avoids that by refreshing only the selected branch.

[The #530 trial](https://github.com/trbarbour/cleap/pull/530) reports 64.6 seconds versus 2.7 seconds for the same choice at 27 open changes. At that old rate, 28 similarly ready entries would cost about 16 minutes **in total readiness scans** over a clean drain. Checking just the relevant entries can be near constant per ordinary selection, but a halt or many refusals can still require a full scan. Even with the patch, `Queue.look` lists open PRs, fetches eligible heads and walks them. `look_at` benefits from warm state and `blocker` may test merges against changing main. Do not extrapolate the 2.7 seconds to the whole cycle. [#541](https://github.com/trbarbour/cleap/pull/541) cites an 11.5-minute build after a cache miss. That is a separate cost.

I counted GitHub PR creations and merged PRs across streams on 24 December UTC, after #526 merged through the creation of #553. Intervals exclude the start and include the end.

| Interval | Opened | Merged |
| --- | ---: | ---: |
| 18:59:43–23:14:29 | 27 | 23 |
| Within that, 19:37–20:48 | 24 | 5 |
| Then 20:48–23:14:29 | 1 | 14 |

The whole interval averaged 6.4 arrivals and 5.4 landings per hour. The burst added 19 more arrivals than landings. Afterwards the queue was catching up. Open PRs include unready work. These rates alone cannot tell how much length slowed integration. If each worker produces a PR every h hours, k workers need k/h landings per hour on average to keep up. A burst can exceed that without hurting service.

**Use throughput as the control.** Split time into discovery, confirmation, refresh and conflicts, CI wait, build and tests, retries and finalisation. Compare like routes and cache states at different ready counts. Allow growth when service stays steady. Hold new submissions locally when extra work would delay selected CI or repeated scans and repairs materially depress landings per busy hour. No numerical queue cap. See I34 in the briefs.

### Would darcs change this?

The per-ready-PR GitHub calls are a property of this integrator. CI does not require that algorithm. A darcs workflow could exchange independent patches and avoid some branch housekeeping. If it rebuilt a candidate against each new trunk and rechecked every pending patch remotely, the same costs would return. Even textually independent changes can interact through Lean imports, instances, generated inventories or resource limits.

Keep the combined-tree guarantee. First measure the cost left after #530 and #541. If runner occupancy dominates, prioritise selected integration jobs over speculative work. If serial validation dominates, evaluate existing candidate and batch mechanisms offline, including failure isolation and the cost of invalidated speculative runs. Neither a VCS migration nor weaker checks are justified by these observations.

## Arithmetic decisions

**M23 and M25 resolve one another's questions.** Prefer a separate rounded certificate after existing sums fail. In a row `a·x + k ≤ 0`, a positive divisor of every coefficient permits division with **ceiling** on the constant, including negative constants. The dot product after division is integral. A rational witness can defeat any nonnegative sum while leaving this integer argument available. Keep the checker separate from the untrusted search. Bind it to the exact premises and requested value. A derivation mentioning the value equation cannot silently prove emptiness of the whole query.

I joined the [M17 input](../scripts/m17/outcomes.tsv), [M21 points](../scripts/m21/points.tsv) and [M23 derivations](https://github.com/trbarbour/cleap/blob/aff3645cc4149236225ec84558f2e77f3efba45c/scripts/m23/derivations.tsv) by **(system ID, value)**. To reproduce, take M17 values 0 and 3 with status `excluded` or `open`, M21 rows with fourth field `found`, and M23 rows with second field other than `any`. Check row counts against distinct keys, disjointness and equality of the union with the input.

| Evidence | Keys |
| --- | ---: |
| No rounding | 842 |
| Input rounding added | 7 |
| Derived rounding added | 3 |
| Positive points | 48 |
| Distinct input and union | 900 |

The 48 points include 11 previously known and 37 further successes. M21's separate count of 48 previously undecided requests includes 11 negatives. Comparing counts alone would conceal that distinction. M23's 1,469 distinct derivations include 617 whole-system cases. Its replay reconstructs declarations and checks axiom profiles. My join checks identities only. The three gains establish what this search needed, without a lower bound on all possible proofs.

Of 562 E whole-system requests, 418 have M23 derivations. **144 remain outside that file.** The estimated split of 110 satisfiable and 34 unsatisfiable uses [M17's external classification](reports/REPORT-M17.md). Only 15 searches stopped, so raising limits alone is a poor first bet. Seek checked points independently and isolate the residuals later. A completed search without a certificate establishes no negative answer.

* **M25 P1–P3** agree. Keep sums first, try rounding next and retain boxes as a reference or for genuinely bounded inputs. Eight of ten exclusions, six without enumeration, and two proofs that this certificate cannot apply make the choice clear. Cap volume before enumeration. Treat 250 as a measurement candidate. Distinguish failure to find bounds, proved obstruction to this method and resource exhaustion.
* **M24 P1–P4** favour early return for fresh searches. The nonnegative coefficients and positive constant contradict natural inputs. Recheck multipliers on the original rows. At 500 the E counts move from 329 to 390, while M22 alone reaches 392. Their gains may overlap. Compare both together at 200 and 500 before choosing. Preserve previously stored proofs where identity matters since 154 old successes change vector. Test dynamic pivoting separately from the fixed-order theorem. Keep search outside repeated kernel reduction where possible.

## Representation decisions

Compare programs by what the intended clients can observe. Record which clients, how choices are named, what is shared and which budget is fixed. A universal property for one family of observations cannot justify erasing information needed by a larger family.

* **REP12** merits a later opt-in comparison for skipped choice-free calls. Keep literal equality first. Require one injective pairing fixed before any run, expose it and test collisions. REP13 transports an entire state by a bijection. That is a different premise. Neither permits choosing a convenient correspondence after seeing an answer.
* **REP16** gives a useful normal form for demands. A previous descendant already exposes its constructor, and an immediately following descendant will expose it. An intervening outside demand can change the trace. Use the 23 irredundant tests for a bit beside a bit pair. Sufficiency at arbitrary depth and necessity at this one shape are different results. Seek a general separating construction before generating hundreds of permanent tests.
* **REP17** closes the constructor observation for the stated equations, exposed constructors and place table. A wildcard may ignore a choice which a pair pattern must inspect, even when Lean equates the ordinary functions. Reuse REP11's four existing queries. Reconcile their reports and separate tables with the fifth, checking one underlying source and the stronger constructor premise. REP15's decision-sensitive conditional illustrates why shape alone is insufficient. Defer a command and any claim about arbitrary generated clients.
* **REP18** use the fresh coin for quantification over all closed bit environments. For one fixed binding, keep the three ordered observations of a shared bit result. Repeated evaluation under the same environment is still open there. REP14 permits insertion of a closed piece under binders. It does not close that gap for an open piece.
* **REP19** retain the current runtime. At five calls even the exhaustiveness flag can differ with guard order. Equal maps preserve dropping for the studied interval closer and allow eventual witness transfer. Changed maps can separate dropping from unresolved indefinitely. Compare checked points by name and keep operational labels visible. Sorting columns could alter cost and cannot solve the changed-map case.

## Validation, proof generation and tests

* **V32 and V34.** V32's post-V33 rerun supports the two repairs. A correct name spine alone cannot detect a duplicated arm. V34 tested the earlier implementation. Do not count its namespace failures as current defects. Recheck the current reader under caller transparency and combined changes. Try local default transparency only on a disposable copy. Preserve rejection of wrong bodies and safe withholding under limits. Check retry state without promising identical heartbeat thresholds.
* **I25** remains the strongest generator candidate. The corrected twelve-binding comparison is 37 s versus 0.95 s. Preserve bindings during unfolding, prove each once, widen scopes explicitly and measure fallback on refusals. Review the four newly proved definitions, two route-sensitive tests and residual key expansion before a production decision. Avoid bundling it with the site reader.
* **I31 and I28.** Use value-based evidence as the first candidate. I28 addresses 47 missed recursive positives for one premise. I31's walk avoids repeated reads but the observed maximum of 18 sites gives little reason to deploy it. Retain the walk for large or sparse examples. Record effective `backward.match.sparseCases = false` for every comparison. Bare `lake env lean` can change both timings and axiom profiles. Keep corrected and historical numbers distinguishable.
* **I30** found no forgotten build test on its snapshots. Support a narrow fixture reachability rule in the existing inventory after review of intentional exceptions. Require an omitted fixture and a legitimately separate fixture as controls. Skip the broad STRAY rule. Textual script references, elaboration and a meaningful assertion are three different tests.

The [dispatch plan](TASK-LEAN-AFTER-526.md) assigns evidence gathering only. Production adoption, audit changes, solver policy and public commands remain separate decisions for Tim.
