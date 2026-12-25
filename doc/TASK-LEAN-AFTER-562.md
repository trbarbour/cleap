# Lean work after #562

25 December 2026 · [Review](REVIEW-LEAN-AFTER-562.md) · [Dispatch](STREAMS.md#lean-after-562) · [Fixed main](https://github.com/trbarbour/cleap/tree/d99d0331be06b63dde9e9b9e9cc046488e780a86)

## Start and ownership

Start **I38, M30 and REP26** if free. I39, M31, REP27 and I40 are independent reserves. M32 waits for #581. Check unpublished work with the coordinator first, especially REP23–25 and M29. Preserve all current owners. These are new investigations. No pending claim is a premise.

* Read this brief then use `d99d0331be06b63dde9e9b9e9cc046488e780a86` for the first seven. Separate branches, worktrees, build outputs, writable stores and logs. No sibling code, shared helpers, production edits, live CI changes, live queue experiments or shared registration edits during the local phase. Stagger submissions. Reserve exclusive timing slots across Lean and Agda. Give repairs and the selected PR priority.
* For task S own new `scripts/s/` (lower-case code), `doc/reports/REPORT-S.md`, `doc/trace/S.md` and, for proof work, `Cleap/Bridge/S*.lean` and `Cleap/Tests/S*.lean`. I tasks use scripts and documents only. Try invasive variants on disposable copies. Keep the main workflows, pruner, integrator, commands and defaults intact.
* Before publication check for duplicates and current consumers. Add required registrations, imports and pins separately. Follow [delivery checks](STREAMS.md#delivery-for-each-lean-assignment). Keep Lean 4.36.0, L13, D29 and stricter local limits. No new axiom, choice, proof hole, native proof shortcut or audit exception. Pin headline theorem profiles. Record actual revisions, commands, compiler settings, controls, raw evidence, unresolved assumptions and checks left to CI. For project measurements use `lake lean` or verify effective settings explicitly.
* A precise obstruction or small counterexample is an acceptable outcome. Distinguish checked proof, finite test and estimate. Any subsequent production change needs its own decision.

## I38

**Validate the replacement for Lake output recording.** Own the offline comparison only. Read [I37](reports/REPORT-I37.md), its scripts, CB1–3, both workflows, the pruner and early build code. Document which build directory survives each early-store path and which traces the candidate reader may consume.

1. Build two fresh worktrees of the same revision with independently copied stores, identical inputs and `--wfail`. Arm A runs with `-o` and the current pruner. B actually builds without it. Derive B's live entries from B alone. No hard-linked writable copies. Do not include trace files left by an earlier invocation. Alternate order and repeat. Record setup, compilation, collection, pruning, transfer size and consumer time separately.
2. Cover empty store, all hits, partial misses including whole-tree modules, a renamed and a deleted target, changed tool options, an extra stale mapping, and an early build arriving before, during and after the ordinary build. Include failed or interrupted builds. Neither a failed build nor a stale directory may publish a live set.
3. Validate pinned formats, scope, hash shape, trace ownership, conflicting duplicate keys, missing or malformed records, absent output files and single-file versus module agreement. Use explicit kinds instead of dummy archive names. Compare exact input sets, per-key output records, retained paths and content digests against A. Explain nondeterminism. Plant a missing trace while its record still exists. If completeness cannot be established locally, state what separate check prevents bad publication.
4. Replay each pruned result into fresh consumer directories with no alternative cache or network and require the actual no-compilation check, warnings policy and downstream checks. Perturb one required file and show detection. Preserve all current pruning refusals and postconditions. Do not delete anything on ambiguous input.
5. Report paired medians and ranges for at least three repetitions per timed scenario when affordable. Supply a proposed comparison-only rollout, then a separate no-recording canary for ordinary and shadow jobs with the old path available from a clean start. No weekly job change. Require zero unexplained differences, successful consumers and a material net saving before switching. Stop on any mismatch. No silent fallback or stale store publication. Include rollback commands for a future reviewer, without running them on CI.

## M30

**Find M26's last four certificates automatically.** Use E:638, E:669, E:5702 and E:8807. Derive small bounds on selected coordinates with rounded combinations and feed the consequences back into the original system. Use the existing M23 format and checker, retaining source row identities. Do not hard-code request IDs, proof lines or the reported bounds into the finder.

Compare against M23 on all E keys and perturbed examples. Include permuted rows, satisfiable neighbours and a variable with no upper bound. Recheck all successes on the original term, record work and stop reasons, and show why a miss cannot be read as a solution. M29 owns projection by eliminating a hidden coordinate. Avoid that route here.

## REP26

**Can the five generated observations be bundled soundly?** Combine landed REP11, REP17 and REP20 for one closed bit pair. Require the four proofs indexed by a common term plus a constructor observation with its own exposure equations and place table. Use REP9's exact observation family. Establish both implications to the corresponding source clients or exhibit the first missing lemma. State explicitly whether the compared terms and clients inhabit the same language.

Use the shared coin versus the choice of whole pairs, a wildcard, a corrupt place table and a cut round. Test replacing only the fifth observation. Keep provenance of the written source separate from behavioural evidence. Do not assume common choice numbering, a general generated-client theorem or automatic extraction from syntax. No command.

## I39

**Give E5 registration mutations a clean control.** Reproduce C3 and C3b on private copies, preserving module identity and imports where necessary. Tabulate baseline diagnostics, then remove exactly one fixture or generator import and check the intended diagnostic is new and specific. Include an unrelated error, changed working directory and a fixture restored after mutation. Compare project options with the old invocation. Determine whether the 57 reported background errors come from reconstruction, environment or the fixture itself. Produce a minimal standalone regression and proposed change. Preserve the original gate.

## M31

**Make the E partition independently checkable.** Start with M17's ordered E requests and M26's manifest. Give a Lean specification of one total, nonduplicated partition by request, with positive derivations and exclusions interpreted on the same original term. Permit several agreeing negative proofs but retain one explicit witness per negative key. Reuse existing checkers. Distinguish results reconstructed only by scripts from proofs directly usable in Lean.

Start with a small mixed slice, including a box/sum overlap and a hand derivation. Reject missing, repeated, swapped, changed-seed and value-versus-existence requests. Prove the join invariant or isolate the missing transport. Measure separate replay chunks before scaling to 562. Avoid one giant declaration, a new finder or importing M30.

## REP27

**What extra observations does a shared pair environment require?** Work directly from REP18 and REP5. Fix a closed pair of bits as the environment, one open piece giving a bit, and clients sharing the result. Compare testing the result and each environment field separately with ordered joint tests of all three positions. Look for a minimal separating example involving a delayed or unused field. Prove a sufficient family or return the exact failed implication. Include waits, unused alternatives and place order. Do not assume #578, repeated calls or constructor-only observers. REP23 owns the different question of residual relations.

## I40

**How much time could better grouping of self-tests save?** Use I37's recorded durations with the current grouping as control. Infer indivisible test units and dependencies from the scripts. Compare four deterministic groups trained on earlier runs and evaluated on later ones. Preserve all checks and inputs exactly once. Keep runner waits visible, report paired critical paths, worst regressions and runner minutes. Include a changed slowest group and sensitivity to a shorter build. No verdict reuse, live workflow edits or dependency on I38. Recommend no change if gains disappear out of sample.

## M32

**Only after #581 lands**, pin a main containing the actual M28 interface. Compare a bounded cache of checked rule graphs with independent replay. Key by exact premises, variable order, result expression and proof format. Never cache nonmembership as a positive answer. Measure construction, lookup, memory, break-even queries and limits on period growth. Include the parity hole, A:13958, repeated versus single requests and a changed guard. Prove that every reported exclusion is licensed by that query's premises. Fall back without a claim on a mismatch or budget stop.
