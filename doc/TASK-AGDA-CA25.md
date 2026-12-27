# CA25 and CAF12

[Review](REVIEW-AGDA-CA24.md) · [Handover](HANDOVER-AGDA.md)

## Dispatch

**Fifteen independent starts** from [#926](https://github.com/trbarbour/cleap/tree/a5558f9c4fc1f028983c2952829f9404ea8a0f84). Read this document separately. Start A, B, D, G, I, L and CAF12 first if capacity is limited. C, E, F, H, J, K, M and N use the same base independently. [O–T](#after-landing) need named landings. Preserve all current PRs and local assignments, including any CA23L work and CI changes. Claude chooses parallelism. Prefer proof studies while benchmark slots are occupied.

- One worktree and build directory per study. For CA25A use only `agda/clients/CA25A/`, `agda/test/refused/CA25A/`, `agda/ca25a/`, `agda/caf3/inventory/CA25A.tsv`, `doc/reports/REPORT-CA25A.md` and `doc/trace/CA25A.md`. Substitute each code throughout. CAF12 owns only `agda/caf12/`, its report and trace. Use disposable copies for mutations.
- No pending study or sibling supplies code, expected answers, performance baselines or proof premises. Leave earlier studies, shared APIs, generator, format, policy, workflows, pin and coordinator files untouched. Use the [single queue](../CLAUDE.md#pull-request-integration) and [integration rules](CHECKS.md). Stagger full checks and reserve exclusive timing slots across streams.

## Acceptance

Connect proofs to the actual landed definitions. State coverage, initial decisions, fuel, order, multiplicity and status where relevant. Include a smallest negative control and a passing neighbour. If a conjecture fails, check the counterexample and prove the useful restriction. Record the base, file roles, commands, results, unresolved assumptions and CI-only checks.

Follow the [two audit classes](ARCHITECTURE.md#agda-audit-classes-and-strictness). Use safe Cubical-compatible checking with fatal warnings. No postulates, holes, unchecked recursion, primitive declarations, builtin bindings or provisional imports in audited code. Keep Strict in approved support. Import required builtins explicitly, including uses in dropped definitions. Inspect inventory proposals and actual import closures. Check refusal discovery and expected diagnostics. Run focused checks, `agda/caf2/run.sh roots` on new core roots relative to agda, the trace check and `CLEAP_AGDA_BASE=a5558f9c4fc1f028983c2952829f9404ea8a0f84 agda/scripts/check.sh` on clean tracked sources. For later starts substitute the selected landed SHA.

For executable studies compare actual output with an independent model, inspect generated calls and count inner work with matched demand. Measure separately under normal optimisation, interleaving seven rounds after warm-up where practical. Report startup, request counts, median and range, allocation, live-data method, raw samples and timeouts. Distinguish formal bounds from compiled behaviour.

## CA25A

**Can fewer keys lose a known verdict?** Compare landed CA19F with CA20F using the sum's keys for solving and all draws as evidence. At equal budget and fuel prove that each known old verdict is preserved or minimise a counterexample. Relate the partial solver states at the point of each refutation. Do not assume the same skips. Test repeated keys, unused draws, a carried draw and an exhausted solver budget. Include a negative case with no evidence. No CA24P dependency.

## CA25B

**Compare evidence on one fixed report.** With CA20F and CA23Q, hold the shorter solver and its report fixed. Prove or refute preservation of each known verdict on going from all draws to sum evidence. Account for decided and repeated keys in the inclusion argument. Exhibit strict improvement and preserve the unknown reason where both are unknown or explain the difference. Include an answer-only draw that still cuts behind a reachable guard. This is independent of A.

## CA25C

**Pass a report to settlement once.** Build a private client over CA23Q that retains the report across quick and final demands. Index the handle by the inputs or provide a closure that prevents mixing reports across queries, fuel or budgets. Prove equality of answers, reasons and settled outcomes for each request order. Compare allocations, report calls and visited nodes with two independent calls. Test a stale report, a skip-free query and a large retained frontier. Keep CA24M and P out of this client.

## CA25D

**Count a block directly.** Start with CA19B.Told and CA15A's store. Compute the length of `solved` without listing rows. Prove the free-component formula in the [review](REVIEW-AGDA-CA24.md#counting-stopped-blocks) or justify a different representation. Extend to the weight of one covered stopped block using CA23F's per-row factor. Exercise contradictions, disequality cycles, repeated and decided keys, zero positions and an extra open requested key. Count solver starts and show the compiled answer does not force a valuation list.

## CA25E

**Count feasible paid prefixes.** Instrument CA22I's actual traversal to return h as well as the upper estimate. Under coverage prove the weighted lower bound in the review and compare with CA23F. Establish refinement as fuel grows up to and through completion. Include x = y, x required, an impossible prefix, an unrequested split as a negative control and presets. Check that the new lower endpoint needs no additional solver starts. Use neither D nor CA24R.

## CA25F

**Select successful rows in request order.** For a covered tree and fixed decisions, count winning rows with a specified request prefix. Use those counts to select the kth success without building preceding rows. Prove equality to filtering CA24L's table, including refusals, order, multiplicity and fate. Test opposing second draws, cut, repeated keys and the last success. Compare with filtering an explicit table. Use CA23P only where the orders agree.

## CA25G

**Prove the pricing bound of CA24I.** Instrument an equivalent private session with stable identities for block occurrences. For a linearly threaded schedule prove erasure and at most one pricing per reached occurrence. Specify whether a repeated status touches the unpriced suffix. Include identical blocks at different positions, zero demand, early cut and a fork from an old session. Compare the abstract accounting with compiled entries under both field demand orders.

## CA25H

**Prove stability of request-order pages.** Fix request, initial decisions, offset and length in CA24L. Establish the exact correspondence as fuel grows. Identify the stable coordinates and the route and fate changes that are possible. Test whether equality of row positions needs coverage and where the interpretation as all completions does. Exhibit a shift after filtering successes and a case that disagrees with the path page. Provide a client that updates a page without revisiting finished rows.

## CA25I

**Budget across openings.** Build a private series of openings using Saved's header and CA23D. Keep one credit across successful, abandoned and refused attempts. Prove a bound on total replay including reopening the same text and distinguish per-text length from total input. Test repeated overrun, syntactic refusal, an in-range count and a session retained while another is opened. Detect a copied balance that can be spent twice. State the sequential ownership hypothesis. No import of CA24O or change to the format.

## CA25J

**Combine bounded memory and safe moves.** Compose CA24B's checker with CA24A's move policy privately. Prove agreement with the counted version after every event, including remaining credit and resumed replies. Cover interrupted validation, decline at one short, exact credit, zero work and an overrun by one. Measure peak and paused memory on both stores for a wide frontier and a long list of answers. Check that attempts to switch cannot refresh credit.

## CA25K

**Which page probes suffice?** Use CA24C's least distinguishing budget for arbitrary stores. For comparable answers give a procedure to recover the first difference from observations of fresh snapshots. Test the conjecture that page equality as a function of budget is monotone. Include initial exhaustion, delayed equal yields and two pages that become equal again. Prove a worst-case request bound in a stated observation model. Charge replays separately from probing a retained snapshot.

## CA25L

**Two general denominations.** Prove the price-direction result in the [review](REVIEW-AGDA-CA24.md#arithmetic-readers) for positive coefficients with the landed draw prices. Enumerate bounded solutions in draw order, handling non-coprime coefficients, empty lines, equality and zero coordinates. A constructive proof using differences between arbitrary solutions is sufficient for monotonicity. Relate the unit-denomination specialisation to CA24G. Reject a strict-increase claim with an actual tie.

## CA25M

**Derive changes between successive fuel limits.** On CA24G's generated change, compute the new suffix from fuel f to f + g and the new status without emitting earlier answers. Prove concatenation, ordering and multiplicity. Test ties that admit two solutions together, an empty increment at a cut, and a final status change with no new answer. Compare late updates with recomputing the full prefix. Keep both the price of arithmetic and the number of rows visible.

## CA25N

**Charge a tree check over a sequence of calls.** Use landed CA23K on successive independent pairs. Carry remaining looks and comparisons through the sequence, and use ordinary search on exhaustion. Prove cumulative conservation and equality of traces. Measure cases where every test fails late and where the first cheap success exhausts one budget. Include a control that restores the comparison budget but keeps the look budget. No dependent continuation or CA23R import.

## CAF12

**Check reproducibility under limited memory.** Extend the evidence of CAF11 in a disposable harness using the current pin. Compare serial isolated checks with bounded parallel checks over ready interfaces. Inject a killed worker, an absent result, duplicate output and a stale interface from an altered fixture. Verify that a retry cannot mask a real refusal or accept missing evidence. Record diagnostics, peak memory and runner seconds. Recommend a pin-change procedure. Do not alter CI, policy, pin or existing harnesses.

## After landing

Verify each named implementation, report and controls on main, including exact batch members. Pin the resulting SHA, review changes against the cited report and rerun the original controls. No CA25 sibling supplies a premise. None of these tasks authorises adopting a shared change.

### CA25O

After **CA23R**, test the [two-left-success example](REVIEW-AGDA-CA24.md#a-first-success-may-produce-no-answer). Instrument permission and record demand before the first visible answer. Implement a private variant that delays preparation until a continuation emits. Prove stream and status equality including a cut before any answer. Measure first, first two and full demand with expensive checks.

### CA25P

After **CA24N and CA23R**, use scoped records for the dependent continuation. Reconstruct actual outgoing decisions and fuel. Prove the full trace equation including the fallback. Compare shared keys early and late, no reuse and a failing continuation. Keep the ordinary first branch as baseline. No dependency on O.

### CA25Q

After **CA24D**, connect the labelled compressed-store notes to source derivations using CA24C. Prove the bounded comparison for one compiled program. Compare two compilations by evidence and show why raw path equality fails. Include silent decisions and repeated equal returns.

### CA25R

After **CA24Q**, decide exact interval preservation for a given refinement using transported positions. Prove necessity and sufficiency for clipped pages, separately from preserving order. Check empty, singleton, clean, lucky and scattered cases. Carry CA23H's powers into ranking below a halt and count bit work as well as tree visits.

### CA25S

After **CA24K and CA24S**, split the common literals by free classes under the caller's solved conditions. Carry polarity through complement links and discharge known classes. Prove the per-tag count, including contradictions and no clauses. Compare cases built against grouping by name on an equality chain. Include a control that forgets a sign.

### CA25T

After **CA24O**, combine funded opening with CA24A's decline rule. Prove that deleting declined moves recovers the funded history, including subsequent texts, remaining credit and first-limit policy. Preserve refusal reasons. Test enough credit for one replay but too little for the next move. Document the proposed additive interface without modifying Saved.
