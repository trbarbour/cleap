# Cubical Agda review after CA25

[Dispatch](TASK-AGDA-CA26.md#dispatch) · [Handover](HANDOVER-AGDA.md) · [Previous round](https://github.com/trbarbour/cleap/pull/927)

## Recommendations for Tim

1. **Keep the approved same-key CA19F client.** The proposed shorter list can lose a known verdict even with sum evidence. Test the first-key repair with the indexed implementation before making another package change.
2. **Offer an optional saved-search opening with credit and guarded moves.** Use CA25T's `while-able`. Keep the current text and trusted opening. A service handling many openings needs separate accounting.
3. **Prefer direct counting for covered Boolean blocks.** CA25D answers the final-count question exactly. Keep the prefix method for clients that already inspect prefixes. Neither decides whether a bounded search has finished.
4. Keep the one-report handle, product heuristics and audit retry policy as experiments pending the checks below. No production, pin or CI change is requested here.

I used [main at #920](https://github.com/trbarbour/cleap/tree/aa683e364f5bcb4fb99c9f21cb377e7c0590e88b). [#939](https://github.com/trbarbour/cleap/pull/939) landed CA24M/Q and [#947](https://github.com/trbarbour/cleap/pull/947) landed CA24D/O, CA23R, CA24P/K/S/N/H. #847 and #919 landed too. The links below pin all twenty CA25 studies, CA24R and CAF12, including C and S from study branches. They are outside that baseline. #927 was open at inspection. Preserve CA23L's owner if one exists. I found no report for it.

I read the reports and traces, checked selected declarations and executable definitions, recomputed recorded medians and tested an arithmetic model. I did not rerun Agda, the audit or the benchmarks. Later tasks require verification of the landed versions.

## Two different changes to the keys

Tim approved the additive client in [#958](https://github.com/trbarbour/cleap/pull/958). [ClientRight](https://github.com/trbarbour/cleap/blob/e9268fd715ad0366a125c552956dd6a06dd9ff67/agda/clients/CA19F/ClientRight.agda) establishes equality of quick and settled replies. [Both](https://github.com/trbarbour/cleap/blob/e9268fd715ad0366a125c552956dd6a06dd9ff67/agda/clients/CA19F/Both.agda) exercises both imports with a proof client. CI passed on that head at inspection. Recheck the integrated tree. Maintain the documented dependency on CA24P. The decision does not extend to shorter keys.

[CA25A][CA25A] changes which subtrees the solver skips. [CA25B][CA25B] changes the evidence used to judge the skips of **one report**. This distinction resolves the apparent disagreement.

### A counterexample even with sum evidence

Take [CA25A.Controls](https://github.com/trbarbour/cleap/blob/bd4a1274c0390c042b14d0913de17d69dc3c0ecf/agda/clients/CA25A/Controls.agda), `late 1 2 2`, budget 2 and fuel 1. All possible sums are even. The first key determines how the solver announces a contradiction. After y = 0, using the already decided y key can expose the clash a step earlier. Pruning that branch hides a cut that walking it would reveal.

| Solver order | Walked nodes | Skipped y branches | Quick verdict with all draws |
| --- | ---: | --- | --- |
| x₀, x₁, y₀ | 3 | 2 | cut |
| y₀, x₀, x₁ | 2 | 0 and 2 | unknown |
| x₀, y₀, x₁ | 3 | 2 | cut |

**Changing only the evidence cannot repair this example.** The first two lists are permutations. At either skip, y₀ is decided and both x keys are open with zero fuel. [Judge.ends](https://github.com/trbarbour/cleap/blob/aa683e364f5bcb4fb99c9f21cb377e7c0590e88b/agda/clients/CA20F/Judge.agda) therefore fails for either list. On the shorter solver's report, the walked part did not see a cut, so both policies give unknown. This last comparison is my deduction from the controls and judge. Check it directly in Agda. The answers and settled outcome remain the empty list and cut.

[Right.safe-same](https://github.com/trbarbour/cleap/blob/bd4a1274c0390c042b14d0913de17d69dc3c0ecf/agda/clients/CA25A/Right.agda) restores the old quick result after forgetting the reason, with all-draw evidence. It keeps the old first key and removes redundancy. Computing that key can still demand the old list. Measure construction as well as solver work. Raising the budget alone is unsafe as a general promise of more information. The old client itself loses the visible cut at budget 3.

For a fixed report, distinctness and inclusion of sum keys prove that pricing them never needs more fuel. [CA25B.Right](https://github.com/trbarbour/cleap/blob/f68a8ada8513414f97810e3248fa4b8d376d1035/agda/clients/CA25B/Right.agda) also preserves the reason if both verdicts remain unknown. Apply that argument to the repaired report and separately establish soundness of the narrower price for its skips. A strict improvement is an observable interface change.

[CA25C][CA25C] is the right design for repeated demands. The [handle](https://github.com/trbarbour/cleap/blob/a32ea27b075cbe363959e2292f13e06f3e5a2e14/agda/clients/CA25C/Session.agda) ties results to the actual inputs by equality. It currently uses CA23Q's sum keys. Port it to the approved contract before offering it to CA19F clients. Keep one shared decision value. Final-first demand retained 16.02 MB in the two-value control versus 1.07 MB in the revised handle. A subsequent quick call still returns its original verdict. The equality proof does not establish GHC sharing.

## Exact counts, selection and refinement

[CA24R][CA24R] compares one test per stopped block with one per paid prefix. [CA25E][CA25E] now proves that h feasible prefixes contribute at least h times the external completion weight, including the step through completion. Return this stronger lower endpoint when those tests are already paid for. A stopped split supplies no feasibility witness. The number of solver starts still doubles with each paid open draw.

[CA25D][CA25D] changes the choice for a count-only observer. Solve the equalities and disequalities once, including repeated keys and presets. A contradiction contributes zero. Otherwise c free store positions give 2^c rows, each with external weight w. [Direct.interval](https://github.com/trbarbour/cleap/blob/92150495e90e3a48ecca07d0c4677bde52adb4a9/agda/clients/CA25D/Direct.agda) spends fuel on open plan splits, counts a reached block immediately and leaves an unpaid split bounded. Preserve coverage and the separate status. This supersedes my earlier suggestion to use a feasibility test by default for this fragment. The count need not be a power of two with disjunction.

[CA25S][CA25S] reduces common-literal branching to free signed classes. Keep polarity when following complement links. A fixed class can force private conditions and a contradictory case contributes zero. Discard infeasible cases before generating their descendants. Require counts per tag. List order remains a different assertion.

[CA25F][CA25F] addresses successful rows in request order. A bit chosen while reading a row must not be inserted into the search's initial decisions. Doing so makes a draw free. Prefer direct filtering for early demand and counting for a distant result. Charge the cost of discovering path order before routing to CA23P. A selector that retains all successful paths still pays for their discovery.

[CA25H][CA25H] gives a stable row address for fixed request and initial decisions as fuel increases. Coverage is needed for the full interpretation as path completions. [CA25R][CA25R] separately decides membership and relative order on clipped path pages. Preserve the first displaced row as a diagnostic. Neither result stabilises rank among successes when earlier rows begin to win.

[CA25G][CA25G] proves a prefix of priced occurrences for one line of marked sessions. On a fork the two lines can repeat their common pricing work. An early status query can stop at a cut and leave later pricing to pages. Make session ownership explicit and keep the compiled counts alongside the erasure proof.

## Saved searches and probes

[CA25T][CA25T] is the candidate for an optional public operation. It opens the existing text, applies `while-able` to each move and compares with CA24O after deleting declined moves. A ready session at 3 with credit 2 left declines the move and can still answer. Compare with the **current** position after paging. Keep a decline, an insufficient allowance, malformed text and a demonstrated overrun distinct. Do not put credit into the stored text.

[CA25J][CA25J] is especially useful for large single allowances. Retain the unspent part of a grant on failure so that an overrun costs exactly the work performed. The reported peak fell from 6.3 to 0.04 MB in the 65,535-answer case. Small calls and large waiting frontiers have different costs. Require a combined proof before replacing T's walk.

[CA25I][CA25I] extends accounting across openings for one sequential owner. The input charge is a logical length. The [desk](https://github.com/trbarbour/cleap/blob/597d121aa26f90b2a613fc9ae3de1d992e61203d/agda/clients/CA25I/Desk.agda) can inspect an extra constructor at a length boundary. With zero input credit, arbitrarily many nonempty attempts still cost zero charged symbols. Empty attempts, lookups, pages, output and closed slots also consume resources. A service needs separate command and live-slot bounds. Test the interleaving in which another opening spends the credit a move would have needed. A successful guard does not reserve future work under a shared balance.

[CA25K][CA25K] rules out binary search on page equality. Use counted probes by answer number for snapshots, or advance both sessions when possible. Distinguish probe count from replay cost. For q consecutive yielding steps, asking for the first 1 through q answers from scratch can already spend q(q+1)/2 transitions per snapshot. Reopening at T adds T per probe. A streaming comparison needs only q steps after restoration. Keep the lower bound's arbitrary-session hypothesis until the hard examples are proved reachable for all sizes.

[CA25Q][CA25Q] closes the compressed-store evidence question within a compiled program. For different forms, align by answer occurrence and compare derivations only after proving the common order assumption in [same-stretch](https://github.com/trbarbour/cleap/blob/e84e904b24a7f090a9a0d5c9efac9e21dc89b4cb/agda/clients/CA25Q/Forms.agda). A certificate of the same derivations alone does not identify their positions or transition times.

## Arithmetic with changing fuel

[CA25L][CA25L] proves price direction for positive denominations and gives a direct enumerator. For the fixed query preserve the declared draw order. Swapping draws to improve prefix behaviour changes a visible choice. A generated source bridge with both coefficients above one remains open.

### Counting without walking the line

Write the nonempty bounded line in descending x as (x₀ − i·k, y₀ + i·j), for 0 ≤ i < n. Use the positive step and gain from [Enumerate](https://github.com/trbarbour/cleap/blob/01e20bdaec3f28eb84b0d3edc41325eecf0e0087/agda/clients/CA25L/Enumerate.agda). When x₀ and y₀ are within bounds, n is one plus the smaller of floor(x₀/k) and floor((c − y₀)/j). Test the two endpoints directly, once for a singleton. Strictly interior points have both coordinates positive, hence

> price(i) = b + c − x₀ − y₀ + 2 + i·(k − j).

Count affordable interior indices by intersecting 1 through n−2 with this linear inequality. Split on the sign of k−j before natural subtraction. Equal steps give all or none of the interior. This avoids traversing the list after finding its start and step. Finding those can still cost up to d trials each.

I checked the count against exhaustive bounded pairs for coefficients 1–6, bounds 0–8, targets zero through one beyond the maximum and fuel zero through b+c. All 923,400 comparisons agreed across 87,480 lines, including empty ones. I used reduced steps and the first solution from the explicit enumeration. This checks the formula independently of the Agda implementation. It does not test the implementation's initial search.

[CA25M][CA25M] gives a useful incremental client for generated change. Qualify “one number” as the additional cursor **given the current fuel**. [Updates.follow](https://github.com/trbarbour/cleap/blob/2529e4bce47b7439444cc870336b89562d23e5e1/agda/clients/CA25M/Updates.agda) carries both. With x + 2y = 2, bounds 2 and 1, the prices of (2,0) and (0,1) are 2 and 3. After fuel 0 or 1 the received count is zero. Granting one more unit produces different replies. Persist cumulative fuel or supply an absolute next fuel. A count also needs the invariant that all earlier affordable answers were delivered. The 49-operation bound counts numeric operations, whose bit costs can vary.

## Products and first answers

[CA25O][CA25O] confirms the earlier review's counterexample. Distinguish the unrestricted wait from `only 2`. Only the former promises no preparation before visible output for arbitrarily many failed continuations. Two failures are a plausible tuning point. They do not bound preparation work. When only the last branch succeeds, waiting indefinitely took 153 ms to the first answer versus 19 ms with the two-success limit. Use the plain stream for small requests where its measured first-page cost is competitive.

[CA25P][CA25P] preserves the continuation's fuel and decisions with scoped records. Its first-success shortcut has the same first-answer limitation, acknowledged in section 6. For complete demand, `captured 40` improved from 172 to 51 ms, while `triangle 60` rose from 19 to 48. Keep ordinary search when reuse is unlikely. A source proof can remove a test. A failed proof search cannot predict whether sharing will pay.

[CA25N][CA25N] supports separate budgets for node looks and comparisons, globally and per attempt. The local cap protects later opportunities from an expensive initial failure. It does not include building a record or executing a continuation. A strategy comparison should include those costs, failed continuations and first versus complete demand.

## Audit advice

[CAF12][CAF12] is a useful pin-change procedure. Keep a complete manifest and fresh interfaces, compare one isolated module at a time against the joint result and retain both attempts. Follow the [runner](https://github.com/trbarbour/cleap/blob/a6a8b8d3fcfff10b49546933162ba09a12e6ae62/agda/caf12/runner.py) in never retrying a diagnostic away. A silent kill is ambiguous. Preserve it as such and respect explicit cancellation. A heap cap plus 150 MB per process is a scheduling estimate, not a hard resident-memory guarantee. The measured peak of 5 GB within an 8 GB allocation is evidence for one host.

Keep this local for now. The 2.9.0 exercise omitted the forged-interface case and did not repeat the whole comparison with this runner. Resolve provisional Cubical library compatibility and test CI cancellation separately before proposing a pin or workflow change.

## Recomputed timing checks

I regrouped 365 sets of seven timed samples across the seven files below. I excluded separate live-memory rows. M uses mutator plus collection time per request. Other rows use elapsed milliseconds including startup. Compare within a row.

| Study and demand | Operations | Median ms |
| --- | --- | ---: |
| [C][CA25Cdata], large frontier, final then quick twice | One handle / repeated calls | 428.4 / 993.9 |
| [D][CA25Ddata], five counts, 65 keys | No guard / inequality chain | 10.10 / 15.00 |
| [E][CA25Edata], 11 paid, all equal | Strengthened lower endpoint / old prefix walk | 182.20 / 179.86 |
| [F][CA25Fdata], 14 keys, different orders, last success | Selection / filtering | 0.88 / 80.81 |
| [H][CA25Hdata], 64 halted rows, 15 units then one | Update / rebuild | 8.63 / 10.93 |
| [M][CA25Mdata], one grant after 900,000 answers | Increment / regenerate and drop | 0.0038 / 177.24 |
| [R][CA25Rdata], 256 keys, last row of halted end | New ranking / prior ranking | 110.41 / 4,398.68 |

D's 1.3 ms headline is consistent with subtracting a 3.38 ms empty-process median and dividing the difference by five. Use the raw batch time for comparisons and label the net value as an estimate.

[CA24R]: https://github.com/trbarbour/cleap/blob/c729110117eafd2f1fc65f3b27d8f97790f67292/doc/reports/REPORT-CA24R.md
[CA25A]: https://github.com/trbarbour/cleap/blob/bd4a1274c0390c042b14d0913de17d69dc3c0ecf/doc/reports/REPORT-CA25A.md
[CA25B]: https://github.com/trbarbour/cleap/blob/f68a8ada8513414f97810e3248fa4b8d376d1035/doc/reports/REPORT-CA25B.md
[CA25C]: https://github.com/trbarbour/cleap/blob/a32ea27b075cbe363959e2292f13e06f3e5a2e14/doc/reports/REPORT-CA25C.md
[CA25D]: https://github.com/trbarbour/cleap/blob/92150495e90e3a48ecca07d0c4677bde52adb4a9/doc/reports/REPORT-CA25D.md
[CA25E]: https://github.com/trbarbour/cleap/blob/814421920d4c64356a66f0de4121a41abfad9478/doc/reports/REPORT-CA25E.md
[CA25F]: https://github.com/trbarbour/cleap/blob/029e28fc254faba5df1a14ae41580ca25ccfc7e8/doc/reports/REPORT-CA25F.md
[CA25G]: https://github.com/trbarbour/cleap/blob/ef972b41868f37950049d4a959d92d37b0c34419/doc/reports/REPORT-CA25G.md
[CA25H]: https://github.com/trbarbour/cleap/blob/e525282d19de8336634c0db240c6156ea4e1fe32/doc/reports/REPORT-CA25H.md
[CA25I]: https://github.com/trbarbour/cleap/blob/597d121aa26f90b2a613fc9ae3de1d992e61203d/doc/reports/REPORT-CA25I.md
[CA25J]: https://github.com/trbarbour/cleap/blob/cd43ad53dd9b8a8c4b402719fe1b9ca5f539ffd1/doc/reports/REPORT-CA25J.md
[CA25K]: https://github.com/trbarbour/cleap/blob/da24ac21f9bca0e0c06cc9667b26b38382211c84/doc/reports/REPORT-CA25K.md
[CA25L]: https://github.com/trbarbour/cleap/blob/01e20bdaec3f28eb84b0d3edc41325eecf0e0087/doc/reports/REPORT-CA25L.md
[CA25M]: https://github.com/trbarbour/cleap/blob/2529e4bce47b7439444cc870336b89562d23e5e1/doc/reports/REPORT-CA25M.md
[CA25N]: https://github.com/trbarbour/cleap/blob/916a05196183ac65b491f2164be2f825a9d00430/doc/reports/REPORT-CA25N.md
[CA25O]: https://github.com/trbarbour/cleap/blob/5bf33d65e2a3e22513c591d186f29d41a2731435/doc/reports/REPORT-CA25O.md
[CA25P]: https://github.com/trbarbour/cleap/blob/ea1ccdd9aef9f7e6f202a5ce4431b31b2165bc93/doc/reports/REPORT-CA25P.md
[CA25Q]: https://github.com/trbarbour/cleap/blob/e84e904b24a7f090a9a0d5c9efac9e21dc89b4cb/doc/reports/REPORT-CA25Q.md
[CA25R]: https://github.com/trbarbour/cleap/blob/f2ff02cd8215385a301c038a3e986bd6e89005c0/doc/reports/REPORT-CA25R.md
[CA25S]: https://github.com/trbarbour/cleap/blob/142326973b08a8405fc2b5b550f0610a7d6c9127/doc/reports/REPORT-CA25S.md
[CA25T]: https://github.com/trbarbour/cleap/blob/d90328959171b95a7b151435be9ab752b566a984/doc/reports/REPORT-CA25T.md
[CAF12]: https://github.com/trbarbour/cleap/blob/a6a8b8d3fcfff10b49546933162ba09a12e6ae62/doc/reports/REPORT-CAF12.md
[CA25Cdata]: https://github.com/trbarbour/cleap/blob/a32ea27b075cbe363959e2292f13e06f3e5a2e14/agda/ca25c/raw.csv
[CA25Ddata]: https://github.com/trbarbour/cleap/blob/92150495e90e3a48ecca07d0c4677bde52adb4a9/agda/ca25d/raw.csv
[CA25Edata]: https://github.com/trbarbour/cleap/blob/814421920d4c64356a66f0de4121a41abfad9478/agda/ca25e/raw.csv
[CA25Fdata]: https://github.com/trbarbour/cleap/blob/029e28fc254faba5df1a14ae41580ca25ccfc7e8/agda/ca25f/raw.csv
[CA25Hdata]: https://github.com/trbarbour/cleap/blob/e525282d19de8336634c0db240c6156ea4e1fe32/agda/ca25h/raw.csv
[CA25Mdata]: https://github.com/trbarbour/cleap/blob/2529e4bce47b7439444cc870336b89562d23e5e1/agda/ca25m/raw.csv
[CA25Rdata]: https://github.com/trbarbour/cleap/blob/f2ff02cd8215385a301c038a3e986bd6e89005c0/agda/ca25r/raw.csv
