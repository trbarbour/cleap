# Lean work after #526

24 December 2026 · [Review and measurements](REVIEW-LEAN-AFTER-526.md) · [Coordination](STREAMS.md) · [Fixed main](https://github.com/trbarbour/cleap/tree/996a0f864889a10246d14cf66635b5794161bcb6)

## When to start

1. Start I34 and M26 locally in spare slots. I32, V35 and REP20 can run independently whenever owners and machines are free. Keep existing reviews and CI repairs first. No need to wait for an empty queue. Do not reopen the ten #526 assignments.
2. For these five use `996a0f864889a10246d14cf66635b5794161bcb6` as the executable baseline. For the last four use a later recorded main containing the named prerequisite, after checking its actual interface. No sibling imports, stacked branches or copied pending implementations. If a dependency is withdrawn or materially altered, reassess it.
3. Keep initial commits local. While selection still pays the old full verification cost, prefer holding new nonurgent submissions. Once the integrator can demonstrate cheap selection and CI headroom, release finished work through the coordinator even with a long queue. Watch ready counts, busy-hour landings, selected-job wait and repair time across both streams. Pause submissions that compete with integration, resume when that pressure clears. If evidence is sparse, offer one and observe the next cycles. Avoid a simultaneous push. Record held work and check for duplication before starting more. No fixed queue ceiling.
4. Use separate branches, worktrees, private build outputs and exclusive timing slots across streams. Record owner, SHA, commands and a reproducible result. Stop at the first shared change needing another owner. Preserve the single integration procedure.

## Common delivery

For task S reserve only new `scripts/s/` (lowercase), `doc/reports/REPORT-S.md`, `doc/trace/S.md` and, for proofs, new `Cleap/Bridge/S*.lean` and `Cleap/Tests/S*.lean`. I32 and I34 are offline scripts and documents only. No live queue operations, production, CI, public command, pin or policy changes. Use disposable copies for invasive experiments. Keep 4.36.0, L13, D29 and stricter local limits.

Before submission compare current main and open work with the local result. Drop duplicates. Recheck imports and examples, add required registrations and pins separately and follow [delivery checks](STREAMS.md#delivery-for-each-lean-assignment). Record controls, axiom profiles, effective compiler settings and counts with denominators. Distinguish a theorem, a bounded observation and a conjecture. A counterexample or precise obstruction is a useful outcome.

## First local studies

### I34

**What delay does each additional PR impose on the selected merge?** Use existing sanitised logs if available and offline fixtures with stubbed GitHub and isolated local Git. Do not run the live integrator. Replay identical front choices with 1, 4, 8, 16, 32 and 64 entries. Vary ready fraction, cold versus warm state, changed heads, conflicts, older blocked entries, refusals and a halt. Separate discovery, fetch, record reads, conflict checks, confirmation and work overlapped with CI. Count calls and bytes independently of simulated latency.

Report the marginal seconds on the critical path, assumptions and uncertainty. Keep real measurements separate from simulation. Check choice, passed entries and halts against exhaustive selection. Repeat on a recorded main containing #530 only once it lands. If #541 also lands, stratify by cache route. Show whether adding ten waiting PRs costs enough time to change busy-hour throughput. Recommend the next optimisation only if a measured component warrants it.

### M26

**Which E systems have checked positive answers?** Regenerate the 562 M17 E `any` requests. Use M21's point methods or an independent bounded finder. Search without imposing a chosen output equation. Recover the output and replay candidates against the original term via checked derivations or membership evidence. State the grammar and any missing bridge.

Return a unique-key manifest with points, replay status, misses and resource stops. Include a mutated point, wrong system, wrong output and satisfiable rows outside the grammar. Never infer emptiness from a miss. After #535 lands the coordinator can join this list to its exclusions and investigate overlaps and missing keys.

## More independent studies

### I32

Inventory Lean timing and proof-profile drivers. Trace working directory, project, Lake target, direct invocation and option overrides. Probe effective `backward.match.sparseCases` on a tiny fresh match under each distinct invocation and the project build. Include the opposite setting as a control. Compare declaration shape and axiom profiles separately from time. Return a driver-to-setting table including unknowns and a minimal rerun list. Check I24 and I26. Leave I25 and I31 corrections with their owners.

### V35

Test the landed V33 reader under caller transparency crossed with namespace shadowing and a local list instance. Use an honest unit, wrong theorem target and duplicated arm. Compare clean imports, reversed order and retry after low limits. Record statement construction, site reading and body comparison separately. Check declaration and registration state. Try default transparency only at the first affected read on a disposable copy. Reject any change admitting a wrong unit. Return a reproducer or bounded negative result. No V34 imports.

### REP20

Can four individually valid REP11 observations be mixed across sources? State exactly what their common index enforces. Substitute one projection of a different pair with matching visible values and different sharing or places. Test a consistent relabelling and an inconsistent table at a wait and at completion. Give a Lean rejection lemma or a minimal accepted mixture identifying the missing premise. Separate source identity, observation equality and generated declaration provenance. If the index excludes the mix, show where construction fails. No fifth observer or command.

## After the relevant merges

### M27

After #540 combine M22 pivoting with M24's early scan. Compare fixed and dynamic orders with and without scanning at 200 and 500 on identical E keys. Recheck multipliers on original rows. Report intersections, losses, changed vectors, cost and stops including E:926, E:690 and E:3288. Prove early-return refinement for the same dynamic policy or isolate the missing invariant. Never assume pivots preserve successes under a cap.

### REP21

After #543 study REP18's fixed environment for a bit-valued piece evaluated afresh at each use. Start with two calls interleaved with reads of the same shared bit. Compare value, ordered events, leftovers and waits. Try different histories yielding the same bit. Supply a separating client or simulation retaining environment decisions while freshening private choices. State whether it generalises beyond two calls.

### REP22

After #532 test whether reversing just an alias can change dropping. Hold interval closer, context, guards, radius and other decisions fixed. Require well-formed reachable branches and inspect exact stores. Prove invariance under explicit hypotheses or exhibit a checked separation. Use the broader map change as a positive control and separate bounded witnessing from dropping.

### I33

After #545 prototype fixture reachability against current default targets on a disposable copy. Reconcile intentional exclusions with reasons, then plant a disconnected fixture, an indirectly imported fixture, a build-only root and a script-only reference. Compare the census with actual elaboration on clean builds. Return the smallest inventory predicate and false positives. Do not install a gate or add exclusions.
