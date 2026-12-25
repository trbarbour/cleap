# Agda work from #559 outside the CLP investigations

25 December 2026 UTC · [Review](REVIEW-AGDA-AFTER-559.md) · [Dispatch](STREAMS.md#agda-work-alongside-ca14)

## Dispatch and handoff

Check the coordinator's local record before allocating work. GitHub cannot show parked branches. Keep every current implementation, repair and review with its owner. None of these tasks depends on CA14, CA15, a pending PR or a sibling. The following limits govern these six tasks only.

* **Now** offer CA16B and CA16C to spare threads. Keep at most two additional branches from start through landing, counting parked work. If an owner already covers a question, choose a different unclaimed row. Prefer A, D, E, then CAF6 as replacements. Never displace integration work or start a duplicate.
* **While waiting** work locally only. No push, draft or branch refresh. Once both slots are occupied, park completed results. Keep the existing [CA14 release conditions](TASK-AGDA-AFTER-528.md#when-to-start) and [CA15 dependencies](TASK-AGDA-CLP.md#dispatch-and-dependencies).
* **Release** after the CA14 first checkpoint including disposition of #550, #551 and #553, and only when the integrator has review capacity. Give ready CA14 work priority. Select at most one of this batch for a PR at a time. Use the existing common queue, rechecking the selected tree before merging. Refill one slot after a landing or explicit withdrawal. Do not treat a green dependent branch as a landed prerequisite.

## Common acceptance

Use [landed #559](https://github.com/trbarbour/cleap/tree/699aec04658327f8d84dddf9de3a7309d8aee0c6) (`699aec04658327f8d84dddf9de3a7309d8aee0c6`) in a separate worktree per code. Read these instructions separately. No imports, patches, generated records, scripts or expected answers from other branches. Do not assume a change in the runtime, inventory, compiler, workflow or merge procedure.

For CA16A own only `agda/clients/CA16A/`, `agda/test/refused/CA16A/`, `agda/ca16a/`, `doc/reports/REPORT-CA16A.md` and `doc/trace/CA16A.md`. Substitute the task code throughout. CAF6 owns only `agda/caf6/` and its own report and trace. No shared edits, pins, CI changes, Lean work or upstream communication. Use a private module prefix. Keep all checked modules under clients. Keep foreign drivers and scripts in the lowercase directory. If a live audit requires entries at selection, supply only the task's own reviewed entries.

Follow the [two-class policy](ARCHITECTURE.md#agda-audit-classes-and-strictness). Start checked Agda modules with `{-# OPTIONS --safe --cubical-compatible #-}` and keep warnings fatal. No holes, postulates, escape pragmas or new full or erased clients. Keep core closures free of support and Strict. Run mutations on disposable copies. Pair refusals with accepted twins and record `-- expect:` and a useful `-- because:` where appropriate.

Before handoff run [the clean check](../agda/scripts/check.sh) on tracked files, confirm discovery and replay [CAF2](../agda/caf2/run.sh) with `roots` on each new core root relative to agda. For scripts include positive and fault-injection tests. Record the base, scope, dependency classes, effective options, reachable builtins, commands and limitations. Distinguish proofs, model tests and measurements. A minimal checked counterexample with the strongest supported replacement is useful. Explain what remains unsafe to adopt. Keep proof work independent of timing slots. Reserve exclusive time per host across streams if measuring.

## CA16A

**Stream through the compressed decision store.** Combine [CA13A](reports/REPORT-CA13A.md)'s direct walk with [CA11C](reports/REPORT-CA11C.md)'s landed lookup and insertion. Use a private definition. Do not edit a selector or switch a join. Relate a trie and list by lookup agreement, then prove walk agreement at arbitrary tree, fuel, related decisions, incoming status and continuation. Derive equal ordered yields, terminal status, prefix results and a consuming fold. Avoid decoding the entire stream in the executable consumer.

Check a cut to the left of a success, an incoming cut, a continuation yielding a sentinel, a decided key at zero fuel, a split inside a common prefix, and conflicting sibling decisions. A prefix of exactly k answers can leave the terminal marker unseen. Include a mutant that skips the right side after a left cut. Compare visited nodes or give a structural work argument. Any space claim requires separate compiled evidence with matched demand on left chains and the generated triangle. Leave that claim open if no measurement slot is available.

## CA16B

**Account for each release on the compressed machine.** Combine [CA13B](reports/REPORT-CA13B.md) and [CA13C](reports/REPORT-CA13C.md). This is a relation between existing machines, distinct from the policy loop in CA14B. Interpret the existing finite trace of go and take operations over compressed states. Prove by induction that the two runs have equal chunk boundaries, values, phases, pending counts and related residual states, including prefixes. Allow zero quota, arbitrary runs of go and repeated takes.

Carry the ghost derivation names alongside the compressed steps. Relate the actual branch and pending item at each advance to the labelled reference. Prove erasure to the compressed releases, then lift exactly-once for affordable occurrences at settlement and the all-source corollary at exhaustion. If value simulation is too weak, identify and prove the additional invariant. No labels in executable state.

Replay the generated two-zeros example with its separate collections. Make a deliberately swapped branch label fail while its erased outputs still agree. Include a cut with pending work, a settled cut, and a drained state still holding answers. State precisely what changes if a client reuses an old state.

## CA16C

**Can an executed search supply its own smaller cache key?** Extend [CA13I](reports/REPORT-CA13I.md) privately. For a fixed tree and fuel collect the identifiers whose lookup was inspected during a full bounded run. Include undecided lookups even at zero fuel. Record requirements relative to the incoming store. Local decisions made while descending are distinct from incoming bindings.

Prove that matching those initial answers in a second store suffices to reproduce the ordered traces, spare fuel and status. The new check must use only the old run's footprint and lookups in the new state. Derive safe continuation replay. Show inclusion in the syntactic key set and a strict example where a different decision in a skipped arm is harmless. Keep tree identity and fuel fixed.

Independently reproduce the [small enumeration](REVIEW-AGDA-AFTER-559.md#a-smaller-cache-key-to-try). Use a decided branch, an open root at zero fuel, a repeated key, shadowed list entries, a failed branch and a continuation reading an omitted key. Reject the control that forgets initial misses. Check that a first-yield footprint cannot justify a full result. Account for the cost of recording and validating dependencies before proposing any cache.

## CA16D

**What must survive a short-circuit list query?** Use [CA13G](reports/REPORT-CA13G.md)'s bounded zero test and its routes. Construct a second observation that inspects the same list after the Boolean result, for example reading the first element only on success. Compare this with resampling a fresh list. Relate the actual sequential derivations to a sum over first routes and compatible second demands. Carry final lookup agreement and state precisely whether the argument establishes order and fuel, or only a derivation bijection.

Test a first zero with a failing tail, a positive head followed by zero, a bound ending just before a zero, and a shared choice of first head between zero and one with a zero second. In the last case both first routes yield true. Show that storing only that Boolean and restarting with fresh decisions can duplicate or mix occurrences. Check the zero bound and constructor failure separately. Do not extend the shared observer interface.

## CA16E

**Test binder renaming independently of the generators.** Start with [CA13F](reports/REPORT-CA13F.md)'s six examples. Define a small typed reference renaming for outer parameters beneath nested single-variable binders. State and prove identity, composition and the law for extending under a binder. Compare independently handwritten expected terms and their interpretations with private declarations permuting same-typed parameters. Include a bound expression containing a further bind and an unused failing argument. Keep pair elimination and the two-new-binder case with CA14E.

Use asymmetric values to catch a well-typed shift. Demonstrate why fixing the bound index while forgetting to lift the older indices fails. Exercise an eta-contracted body and both shared and fresh uses. Keep the reference free of the expansion helper under test. Separate the general reference theorem from the finite generator checks. Give a minimal regression set that still distinguishes all six original forms. Do not promote fixtures or change the registry.

## CAF6

**How much does a new study cost the existing Agda checks?** Investigate offline on #559. Reconstruct group discovery, ordering and assignment in [check.sh](../agda/scripts/check.sh). Verify against the actual script on a disposable tree. Produce a manifest of source, accepted and refused coverage by group and job. Account separately for modules checked again through imports. Count a discovered root once even when it is imported by several jobs.

Insert one private group near the beginning, middle and end of the sort order on copies. Compare the present alternating assignment with one deterministic alternative that keeps existing groups stable. Show what moves, coverage, imbalance and repeated dependency work. Include a missing refusal, duplicate group, empty group and identical name under both clients and refused. Keep expected rejection diagnostics. Distinguish estimated load from wall time. If timing, use the same pinned toolchain and equivalent clean builds with isolated host slots.

Deliver local replay, counterexamples and a recommendation, including a reason to keep the current scheme if appropriate. Do not edit live workflows, relax checks, change routing, contact GitHub, run hosted batches or depend on I34 or I35.
