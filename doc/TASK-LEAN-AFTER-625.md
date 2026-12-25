# Lean assignments after #625

25 December 2026 · [Review and decisions](REVIEW-LEAN-AFTER-625.md) · [Dispatch](STREAMS.md#lean-after-625) · [Fixed tree through #652](https://github.com/trbarbour/cleap/tree/c353322ba229bb862f5ac0eda121e833d5f614bd)

## Dispatch

Start from `c353322ba229bb862f5ac0eda121e833d5f614bd`. After checking ownership, give priority to **M38, M40, M44, REP31, REP32 and I41**. All fourteen are available immediately. Claude chooses parallelism according to memory, build capacity, review capacity and other active work. No task imports another new task. The priorities indicate value, not dependencies. Protect existing Agda, pilot and I38 owners. Only comparative timings need exclusive slots. Do untimed preparation in parallel.

* One owner, branch, worktree, writable store and build directory per ID. For ID S use fresh `Cleap/Bridge/S*.lean`, `Cleap/Tests/S*.lean`, optional lower-case `scripts/s/`, `doc/reports/REPORT-S.md` and `doc/trace/S.md`. I41–42 use only their own scripts, fixtures, report and trace. Do not change landed experiments, shared scripts or workflows. No new public command, production adoption, upstream contact or live queue experiment.
* Follow [Lean delivery checks](STREAMS.md#delivery-for-each-lean-assignment). Lean 4.36.0, L13, D29, no choice, proof holes, native proof shortcuts, new axioms or exceptions. Pin headline profiles at most to `propext` and `Quot.sound`, respecting stricter limits. Include all required imports, registrations, inventory and pins with each study. Keep common additions mechanical. One integrator resolves overlaps, regenerates and verifies only the selected landing under [rule 5](CHECKS.md). Never weaken checks to form a batch.
* Give the precise claim, executable example, adverse control, trust boundary, reproduction commands and recommendation. A checked counterexample or reduced obstruction is a useful result. Distinguish refusal, timeout and no solution. Freeze inputs, limits and metrics before comparisons. Record raw data, versions, hardware and project options. For timing alternate order across repeats, separate warm and cold runs and show tails and failures. Release ready PRs as capacity allows. Avoid refreshing bystanders or waiting to fill batches.

## Finding answers

### M38 — check a derivation at the command boundary

From [M33 §5](reports/REPORT-M33.md) and landed M23, model a private rule beside the existing multiplier route. Connect accepted evidence to exclusion on the **original** request, for guard-only and value-equation cases separately. Identify exactly which reification, dimensions and definedness premises are used. Replay an M30 example that multipliers miss. Change a row reference, rounding divisor, target value and source independently. Require rejection of invalid evidence and preserve fallback. Report the smallest missing production interface. No command edit.

### M39 — when to try M30

Use the landed M33 harness and existing replay theorems only. Compare today's command, command then M30 on misses, and eligible M30 then unchanged fallback. Model the latter two privately, labelling simulated costs, and separate search, conversion and kernel time. Include the 70 shared successes, misses, outside-grammar cases, hints and choices. Check answers and retained sources, flag any changed observable, and report median, p95 and worst paired regressions by class. Keep M27 as a challenger on fresh adversarial rows. Archive any M27-only case. Do not count generated cases towards the client threshold.

### M40 — recover points without exporting splits

Replay [M34](reports/REPORT-M34.md) stops with zero, one and up to twenty splits after M30. Compare an equal-work unsplit point search. Return only a candidate assignment, checked against the original term using landed point evidence. Reject a point valid only after dropping a guard. Include a budget exhaustion and a known infeasible case. Reconcile the 3,078 recoveries, separating search effort, replay cost and cases still requiring exclusion. Do not pass a tree to the command.

### M41 — round compound bounds

Extend a private copy of the M30 search strategy with bounded generation of sums on two variables and integral rounding, still emitting **only** M23 evidence. Begin with M34’s hand examples. Replay the ten split exclusions and 18 unresolved cases, plus satisfiable neighbours. Compare facts, rounds and proof size under the same caps. Test negative constants and a deliberately over-rounded inequality. Require independent checker acceptance. Report where a tree still wins without claiming necessity from a timeout.

## Exact projection

### M42 — certified row thinning

At the [M35](reports/REPORT-M35.md) link boundary prove equivalence for duplicate rows, weaker bounds on identical left sides and inequalities implied by nonnegativity. Preserve the map lifting visible solutions. Retain contradictory constant rows and test reversed inequalities and a strict one-unit gap. Compare peak and final row counts and refusals on the 45 requests in fixed orders. Document which savings require more than these simple rules.

### M43 — choose a unit order

Run unmodified M35 links with deterministic greedy and bounded backtracking policies. Compare with every permutation for small systems and include an order that creates a 2. Track original column identities across deletions. Check successful outputs via the landed chain and lift a witness. Separate unsupported columns, branch cap and row cap. Report peak rows and additional completions on the 45, without assuming thinning. Show why a different lifted witness is acceptable here.

### M44 — mixed coefficients in one column

Using [M36](reports/REPORT-M36.md), prove equivalence under positive integral scaling of each entire row. Construct the common magnitude from nonzero absolute coefficients, handling an absent column separately. Show the transformed split succeeds under stated input conditions and compose both directions of projection with witness recovery. Test ±1, ±2, coprime 2 and 3, zero rows and a negative constant. Include the midpoint obstruction and a broken constant scaling. Measure coefficient growth on the previously unsupported cases. Stop at one column.

### M45 — lazy coverage of remainder cases

Use only M36’s existing common-magnitude fragment and M30. Traverse residue vectors on demand with explicit case and work caps. Prove what licenses early success and what licenses exclusion using the landed coverage equivalence. Replay original points and every required negative certificate. Delete one class, duplicate another and cut the budget just before completion. None can justify exclusion by count alone. Compare visited cases and evidence size with full enumeration at small dimensions and give a refusal before allocating an enormous product. Keep M37’s single-class result distinct from coverage.

## Representation and clients

### REP31 — derive the link used for counting

Start with [REP28](reports/REPORT-REP28.md) and an explicit finite world. Choose a small source grammar of fresh finite draws, sharing, equality and tests. Derive `LinkedTree` uniformly in fuel for its translation, or isolate the first unsupported constructor. State goodness, freshness, reader and budget premises separately. Instantiate the guarded count with aliasing and a fixed bit. Break freshness, omit an ID and cut a run. Show what fails in each. No cross-round sum or general generator claim.

### REP32 — can three tests be dropped?

Formalise [REP29 §4](reports/REPORT-REP29.md) for the exact shared three-field language. Use finite weights with common denominators, including unequal branch depths. State the coupling at a first divergence, prove the conditional reordering identity, then use positive weights to turn zero expected additional cost into zero on every reachable run. Test a prefix whose alternatives are consumed in a different order. Derive all three missing observations from the 23, or exhibit the first false or missing lemma. Keep the two-field control. Do not replace the 26-test decision procedure.

### REP33 — try to separate the 23 independently

Without assuming the averaging argument, vary REP29’s bounded search over uneven demand depths and shared choices. Freeze grammar, sizes and symmetry reductions. First recover a known necessary-order witness and the REP27 two-field separation. Seek agreement on the 23 with disagreement on one omitted order, rotating the field. Translate any hit back to actual source pieces and check all 26 in Lean. Distinguish unrealizable abstract trees, bounded exhaustion and solver unknown. Publish bounds and replayable inputs. A negative search proves no general reduction.

### REP34 — generate the five privately

Use [REP30](reports/REPORT-REP30.md) and REP26 to prototype a test-only producer from one text, retaining one record. Generate the four match obligations, table and constructor evidence and run the inspector last. Separate which claims require text, common structure and checked behaviour. Test whitespace, multibyte offsets, borrowed and wildcard families, and a matching record attached afterwards. If emitting declarations, test registration, injected late failure, complete rollback and retry. Measure handwritten obligations removed and build cost. Recommend whether a command earns its maintenance cost.

## Integration studies off the live queue

### I41 — can generated lists be reconciled safely?

Extend the evidence of [I36](reports/REPORT-I36.md) in scratch repositories only. Reconstruct at least two of #632, #634, #636 and #639 from their reviewed changes on a common historical base. Record any intervening dependencies. Compare serial regeneration in both orders with regeneration from the union of independent inputs. Require identical tracked trees, exact member attribution, clean second generation and the full applicable combined Lean checks. If history is unavailable label any synthetic control.

Identify the smallest possible whitelist of purely derived paths. Reject a manual extra import, missing entry, duplicate owner, changed generator, audit policy edit and overlapping source. Include #633 as a must-stay-alone control. Show how to detect a discarded reviewed change even when regeneration would hide it. Estimate opportunities and costs separately from the four-ready threshold. Report blockers to atomic landing and rollback. Change no admission rule.

### I42 — distinguish a stalled download from a refusal

Reproduce the failure shapes in [§3.20](integration/merge-log.md) with local fixtures and a fake clock. Compare refused response, accepted but silent transfer, slow progress, truncation, corrupt archive and success after retry. Identify which events the current action actually exposes. Propose a bounded timeout and retry budget within the job limit. Test cleanup, intact validation, terminal failure and prompt surfacing of a missing verdict. A partial store must never be consumed. Give the smallest proposed change and rollback, with no network fault injection, workflow edits or changes to the pilot.
