# Constraint logic programming investigations for Claude Code

[Reading note](NOTE-CA13H.md) · [Architecture](ARCHITECTURE.md#solutions-witnesses-derivations-and-observations) · [Dispatch](STREAMS.md#constraint-logic-programming-in-agda)

## Dispatch and dependencies

These are reserve studies. Preserve the [CA14 checkpoints and owners](TASK-AGDA-AFTER-528.md#when-to-start). No new slots, pushes or submissions are authorised by these briefs. The coordinator can release independent work as capacity returns under the existing queue. Use one owner per code. Do not start a second implementation of CA14C.

| Task | Question | Earliest safe implementation base |
| --- | --- | --- |
| [CA15A](#ca15a) | Does actual solver enumeration implement the fixed-draw observation? | After CA14C lands and its statement is reviewed |
| [CA15B](#ca15b) | What does one lazy derivation represent? | Fixed landed base below |
| [CA15C](#ca15c) | Which laws let a client change solvers? | Fixed landed base below |
| [CA15D](#ca15d) | Can callers refine a symbolic answer without enumeration? | Fixed landed base below |
| [CA15E](#ca15e) | When can solver evidence replace a failing subtree? | Fixed landed base below |

Use [this landed revision](https://github.com/trbarbour/cleap/tree/202c9188b9b5bf6dd1a5f99828df69b08108bf6c) (`202c9188b9b5bf6dd1a5f99828df69b08108bf6c`) for B through E. They may use the landed CA13H modules directly. They need no sibling result. Use the same examples as specifications, never another branch's expected outputs. For A record a coordinator-selected main commit with both studies present. If CA14C changes scope, identify the missing theorem before attempting composition. Never consume an unmerged implementation. Shared integration follows separate review.

## Common acceptance

* Work in a private worktree and branch. For CA15A own only `agda/clients/CA15A/`, `agda/test/refused/CA15A/`, `agda/ca15a/`, `doc/reports/REPORT-CA15A.md` and `doc/trace/CA15A.md`. Substitute the code throughout. Keep private module prefixes. No edits to shared sources, prior studies, pins, workflows, Lean or indexes. If a live gate requires entries at selection, add only the task's own inventory under the then-current policy.
* Follow the [two-class audit](ARCHITECTURE.md#agda-audit-classes-and-strictness). Use checked modules under clients with `{-# OPTIONS --safe --cubical-compatible #-}` and fatal warnings. No new axioms, holes, unsafe escapes, full or erased dependencies, or support imports in core. Keep any foreign drivers isolated. Prefer proof studies. No performance claim from reduction or a structural count alone.
* Define the observation and independent specification before writing the implementation. Name the context, visible variables, witness or occurrence identity, source order and fuel where applicable. Explain which states the representation rules out, why, and which properties require further proof. Include an accepted example beside each intended refusal, with `-- expect:` and a meaningful `-- because:` where applicable. Use disposable copies for mutations.
* Check focused cases locally, then run [the clean pilot](../agda/scripts/check.sh) on tracked sources and [CAF2](../agda/caf2/run.sh) with `roots` on each new core root relative to agda. Check discovery of accepted and refused files. Record base, commands, versions, options, classes, reachable builtins, evidence and limits. Follow the active integration checks again on refresh. Distinguish proved, tested and conjectured claims. If a target fails, submit a checked minimal counterexample, the strongest supported replacement and the precise remaining obligation.

## CA15A

**Connect the enumerators without weakening the observation.** Preserve [CA14C](TASK-AGDA-AFTER-528.md#ca14c) as the solver-independent path specification. Translate its accepted Boolean guards and ordered context into CA13H problems. Prove satisfaction in both directions for corresponding valuations, including any reversal between age order and key order. Prove that solving followed by readout enumerates the rows represented by those paths. Compose with CA13H's `same-list` and CA14C's actual theorem. Exhibit the two inverse maps for successful paths and models. Account separately for order, composing an explicit permutation if required.

For a deterministic return function, restrict to the fibre above a visible result. Show why mapping over rows retains multiplicity and deduplicating after projection can lose it. Test zero variables, unsatisfiable guards, one open hidden bit, reordered keys, two equal visible returns and fuel one below a nonempty draw prefix. Exhibit a counterexample to transferring an unbounded answer theorem to a bounded status. Deliver an explicit statement of exactly which clients could substitute this solver.

## CA15B

**Move from total rows to demanded decisions.** Define a finite fragment with deterministic leaves, failure and Boolean tests by key, allowing repeated reads and unused keys. Start with no independent branch labels. Define execution under a total valuation separately from labelled search. Associate each terminal path with the partial assignments it actually demanded. Prove that every total row follows exactly one feasible terminal path, including failures, and that its region consists precisely of the consistent extensions. At bounded fuel include cut regions or restrict the theorem explicitly to sufficient fuel.

For unconstrained bits derive the size of a region from its unread keys. Check `if x then y else False` with three successes, four rows and two visible values. Add the later constraint y = true. Show that choosing false for every unread bit too early loses a valid continuation. Include a repeated-key guard and an unreachable inconsistent path. Add one independent duplicated alternative and demonstrate where disjointness breaks if the label is forgotten. State what extra data restores it. No general symbolic executor required.

## CA15C

**Specify a small constructive constraint domain.** Write an abstract signature for a context, valuations, constraints, a store and its membership predicate. Specify a fresh variable by extension and restriction. Give exact update and joint projection laws, a witness operation for confirmed stores, and a separate result for refuted or still-undecided obligations. Separate optional complete consistency, entailment, counting and enumeration capabilities from the minimum needed by a client. No generic choice of witnesses from mere existence.

Instantiate the shared part twice, using the age-indexed store and a small independent finite table or predicate representation. Prove a client asking about two visible bits gets the same possibility answer. Prove the projection universal property by explicit witness maps for the supported suffix operation. Explain what stronger assumptions arbitrary elimination needs. Check equality versus disequality with identical marginals, reversed aliases, and two stopped prefixes with opposite final verdicts. Use the three-model disjunction to test the interface's limits. Recommend only operations used by the client. Keep the signature private.

## CA15D

**Return a residual answer and use it twice.** Define a private answer carrying a visible expression, private context and residual store. Its instances must use one valuation for all components. Implement at least one nontrivial refinement and one composition with fresh private variables. Prove soundness, non-vacuity for confirmed answers and coverage against independent finite rows. Prove refinement agrees with conjoining the constraint before readout. Supply a direct symbolic path that avoids enumerating all rows between calls.

Return $(u,u)$ with one open bit, constrain the second component and recover the first. Contrast two independent private bits, intentional sharing, accidental name capture and two independent completions for a single pair. Hide only variables no longer in the caller's interface. Where two hidden extensions agree visibly, show exactly which information projection forgets. Keep unresolved obligations when a run stops. Provide a caller that distinguishes a residual relation from one selected witness. State separately what extra evidence a bag collector would need.

## CA15E

**Certify one useful pruning step.** Choose a finite tree fragment whose branch guards are conjunctions of CA13H atoms. Give an independent meaning to a branch under its incoming decisions. Prove that every successful source derivation induces a satisfying extension of the accumulated constraints. This direction is sufficient for sound rejection. Only then use a checked contradiction to skip the branch. Leave unsupported and stopped checks on the reference path with all obligations retained.

Prove preservation of the chosen success observation and give a structural measure of the work avoided on one example. Test an alias-chain contradiction, a satisfiable sibling returning a duplicate, a repeated key and a stopped check whose remaining constraint decides the outcome. At zero fuel compare a fresh draw followed by an impossible guard with immediate failure. Preserve the reference cut by separate evidence or return the solver verdict separately and restrict the theorem. Distinguish the constraint budget from search fuel. Show why a certificate of impossibility alone cannot change the exposed status. Identify the next proof needed before any runtime adoption.

## Joint review

After landing, compare the results by observation. Can symbolic refinement and pruning be composed without losing scope, occurrence identities or status? Which capabilities have two working representations? Recommend the smallest shared component supported by the examples. Keep adoption, changes to the runtime, new foundational dependencies and upstream communication out of this batch.
