# Agda work while CA11 is in CI

24 December 2026 · [Review](REVIEW-AGDA-THROUGH-488.md) · [Dispatch](STREAMS.md#independent-agda-work-during-ci)

## Start now

Use landed [#488](https://github.com/trbarbour/cleap/tree/358a91a185df26274b9823186eb7c33230a65e7b) (`358a91a185df26274b9823186eb7c33230a65e7b`) as the common implementation baseline. Start separate worktrees at that revision, reading these instructions from the documentation PR. Record the starting commit. Existing owners retain their open PRs, fixes, reviews and joint handoff. Before allocating a slot check for work already underway. Develop and test locally while the integration queue runs. Stage PR submissions as capacity permits. Do not keep refreshing waiting branches.

All nine tasks stand on their own. No imports, patches, generated artefacts, tests, expected numbers or experimental tools from a pending branch. A report can motivate a question. Reconstruct the example and justify the result independently. No new task waits for another new task. In particular, do not use the proposed split interface, compressed trie, payment module, machine or CAF3 candidate. Leave CA11B with its owner. Do not reopen the CU stream.

## Ownership and checks

* One owner, branch, worktree and PR per code. For code CA12A, for example, write only `agda/clients/CA12A/`, `agda/test/refused/CA12A/`, `agda/ca12a/`, `doc/reports/REPORT-CA12A.md` and `doc/trace/CA12A.md`. Substitute the full task code throughout, use its own module prefix and private registry. Keep all safe Agda code, including any measured support module, under the assigned clients prefix. Reserve the lower-case directory for replay scripts, records and foreign entry points. No symlinks. Leave shared modules, existing studies, lists, documentation indexes, pins, CI, Lean and integration scripts unchanged. Run any proposed shared edit solely on a temporary copy.
* Follow [the audit policy](ARCHITECTURE.md#agda-audit-classes-and-strictness). Checked modules start with `{-# OPTIONS --safe --cubical-compatible #-}` and keep warnings fatal. No proof holes, postulates, unchecked recursion, replacement code or new Cubical theorem clients. Keep I/O outside both audited classes. Prefer core-only modules. Identify executable support explicitly. Never import it into a core dependency.
* Run [the clean pilot check](../agda/scripts/check.sh) on tracked sources, and [CAF2](../agda/caf2/run.sh) with `roots` on every new core root using paths relative to agda. Check that the new group and refusals were discovered. Give each refusal its intended `-- expect:` diagnostic, optional `-- because:` and a passing twin. Run isolated drivers separately. Record path, module, class, effective options, reachable builtins and reason for exclusions in the task trace. Do not modify a pending inventory. The coordinator reconciles landed files before gate activation. If the gate is already live on refresh, follow the then-current reviewed policy and add only the task's own inventory entries.
* Give a minimal checked example, general claim with precise hypotheses, distinguishing counterexample, replay command, limitations and proposed next decision. Separate machine-checked statements, models, runtime observations and assumptions. A failed conjecture with a checked counterexample is useful. Complete the independent subcases and report the narrowest obstruction. Do not weaken a statement silently.
* Reserve exclusive timing slots only during measurements. Validate output first. For performance claims use one host and build, equal demand and budgets, one warm-up and seven interleaved runs, with flags, limits and raw samples. Distinguish elapsed time, CPU, allocated bytes, process RSS, RTS memory held and sampled live data with collection counts. Report skipped or censored trials. Use operation counts when timing is unavailable.
* Use the [single queue](../CLAUDE.md#pull-request-integration). Recheck the selected change against current main before integration. Report any difference from the fixed baseline. If a shared definition has moved, adapt the private consumer and revalidate its theorem. Shared migrations belong to the coordinator.

## CA12A

**Enumerate occurrences by increasing price**

Use [CA11E.Price](../agda/clients/CA11E/Price.agda) and Runtime. Build a finite scheduler that keeps the current price layer and the next. Follow already decided choices in the current layer. Defer both children of an open choice to the next layer with separate extended decisions. Stop at the budget, retaining evidence of any unresolved work. Avoid rescanning the root and sorting an already completed list.

Prove nondecreasing prices, soundness, injectivity and coverage of affordable derivations at every fuel, including duplicate values. Establish the status separately by comparison with the reference. Give a stable tie rule. Check that extending a budget preserves a prefix for this implementation, and exhibit where list equality with depth first fails. Use a shared-key example, a deep left success competing with a shallow right one and a branch ending only in failure. Measure maximum layer width and work to first answer on small trees. No dependency on the suspended machine or any other price study.

## CA12B

**Account for failing paths in exhaustion**

Start with [need](../agda/clients/CA10E/Fuel.agda) and [Price](../agda/clients/CA11E/Price.agda). Define terminal paths that end in either a returned value or failure, including the initial decision environment. Relate successful paths to existing derivations. Prove that need is the maximum fresh-choice count over reachable terminal paths. Supply both an upper bound and a path attaining it, including an all-failure tree. Use structural recursion without enumerating a completed answer list.

Derive a precise sufficient and necessary condition for using the maximum successful price alone, specifying the empty convention. Produce a checked diagnostic witness when a budget misses a terminal path. Test an unreachable expensive branch below a decided key, a root failure, and a success beside two deeper failures. Compare small computed thresholds with Runtime. Leave the scheduler and source syntax untouched.

## CA12C

**Compose costs through shared decisions**

Use [CA10G.Sequence](../agda/clients/CA10G/Sequence.agda) and CA11E. For a derivation of a bind, relate its price to the sum of the first price and the continuation price starting from the first final decisions. Then express what changes under restart from the common initial state. Define finite support of newly decided keys, excluding the starting domain. Show repeated keys count once, and state a union or overlap formula for compatible restarted paths. Prefer an additive identity to subtraction on naturals.

Prove the threaded equation first. Prove the restarted result or isolate the exact missing support invariant with a checked restricted case. Exercise disjoint draws, one shared key, conflicting decisions, shadowed initial bindings and two intermediate results erased by a constant continuation. Explain why cost of one labelled occurrence cannot certify exhaustion. No changes to CA9C or CA10G.

## CA12D

**Solve the bounded payment relation directly**

Build a separate specification from x ≤ b, y ≤ c and x + 2y = t. Use [CA10F's walk](../agda/clients/CA10F/Closed.agda) twice with a local pure equality test as the reference. Never import a payment implementation or its fixtures. Derive an ascending interval of y, reconstruct x, and enumerate only that interval. Check feasibility before natural subtraction. Prove each solution appears exactly once and prove the order by comparison with the two draws.

Filter by the [price formula](REVIEW-AGDA-THROUGH-488.md#independent-check-of-the-change-query). Prove the path status separately, including zero bounds. Expose two distinct interfaces, an exact replay at a budget and a mathematical solution or refutation independent of fuel. Show why early refutation cannot silently replace a reference cut. Check (t,b,c) = (120,120,60) at 90, 121 and 180, target 241, parity gaps, zero and overpayment. Include a locally generated grid control, counts of candidate pairs and a compiled small comparison. Hand off a theorem on the local walk only. Connecting a generated source is a later review.

## CA12E

**Derive translations for deterministic recursion**

Inspect [Link.Derive](../agda/src/Link/Derive.agda) and [Link.Places](../agda/src/Link/Places.agda). In a private module or reproducible disposable transformation, add a proof producer for one certified numeric match whose step allocates no fresh choices. Describe the accepted syntax and show the translation premises that justify an empty step region, including calls. Absence of a choice token in the immediate syntax is insufficient.

Start with a zero test and a predecessor with a failing zero arm. Then attempt the existing weigh recursion. Compare to an independently written translation on an input containing a shared choice. Reject an indirect choice through a callee, wrong predecessor, altered step and unsupported recursion. Include a valid neighbour for each negative. Prove the emitted terms against the original lifted bodies. Record remaining handwritten obligations and checking cost. Stay within one and two arguments. No common generator changes.

## CA12F

**Translate calls of arbitrary arity**

Generalise the argument-spine evidence in [Link.Places](../agda/src/Link/Places.agda) in a downstream module. Give an inductive rule for the actual context and environment order, placement of each argument, separation from the callee and separation of sibling supplies. Recover the zero-, one- and two-argument cases. Preserve legitimate sharing through a variable. Avoid assuming independent effects merely because argument positions differ.

Apply the rule to a private generated three-argument and four-argument nonrecursive declaration, using asymmetric values, an unused failure and shared versus fresh choices. Check correspondence at arbitrary input where supported. A swapped slot, two colliding supplies and an ignored argument forced eagerly must be detected. Report whether proof construction scales with arity and whether the generator reveals a narrower limit. Do not depend on a new match rule.

## CA12G

**Give pair elimination a source meaning**

Use [CA11G.Boundary](../agda/clients/CA11G/Boundary.agda) and [Meaning.Demand](../agda/src/Meaning/Demand.agda). Model one nonrecursive match on a pair of naturals in a local extension, with a body that can ignore both fields, select either one or read both. Account for the outer constructor demand even for a constant arm. Give explicit binder order, demand combination, branch sharing and an operational correspondence to the existing lifted pair example. State exactly which observer sees the result.

Distinguish absent demand, failure before the pair and a constructed pair with failing fields. Include a choice of pairs, independent field choices and reading one field twice. Refute eager full observation and the rewrite of a constant match to an unconditional constant. Preserve occurrence labels or identify precisely which statement loses them. Keep the existing MatchOnPair refusal green. Deliver a semantic proposal before proposing new production syntax.

## CA12H

**Check a declaration against an independent source**

[Link.Certify](../agda/src/Link/Certify.agda) rechecks a registry entry by recomputation. Test the remaining shared-translation risk on two or three small declarations from [Kics.Examples](../agda/src/Kics/Examples.agda). Independently specify the expected source terms and binding sites for a shared draw, a fresh draw and a choice with equal values. Compare to the actual certified entries. The oracle must not call the reifier or generate expectations from its output.

Provide a checked source equality or a narrower labelled relation with an explicit trust statement. On copies, shift a variable, freshen a shared use, and consistently change both outputs of a miniature producer so the two still agree with each other. Show which checks catch each fault. Include a control with equal value bags but different origin information. Distinguish written text, elaborated declaration, generated source and user intention. Keep scope small. No demand for a general parser or a verified reflection engine.

## CA12I

**Reuse the lookup path when splitting**

Work on the landed [CA10D trie](../agda/clients/CA10D/Trie.agda) only. Implement one descent that returns an existing decision or a reusable path for creating two persistent sibling states on a miss. Prove its lookup and both update equations against the ordinary operations, including internal terminals and the empty key. Show sibling isolation, no mutation of the parent and ordered search agreement for every fuel. Avoid constructing either branch on a hit or forcing the unused sibling in a head-only observation.

Count descents, rebuilt nodes, retained context and allocations separately. Compare with two ordinary inserts on generated chains, the shared triangle and long sparse keys, holding the join and observation fixed. Include prefix overwrite and a leaking sibling control. State where preserving the path costs more than retraversal. Do not import or anticipate a compressed representation. A later integration can decide whether the idea transfers.

## Later comparisons

After individual review, the coordinator can compare A's emitted layers with B's terminal witnesses, C's costs with an explicit shared call, and D's interval solutions with a separately certified generated query. Test E and F together only on a disposable copy first. Compare G and H on whether a changed binder or unwanted demand is actually detected. Reassess I against any new store only after separate agreement proofs land. Preserve negative results and skip any comparison whose prerequisites fail. These comparisons are outside the nine implementation PRs.
