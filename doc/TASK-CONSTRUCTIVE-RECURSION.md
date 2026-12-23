# Constructive recursion while production stays on Lean 4.36.0

23 December 2026 · [Production baseline](https://github.com/trbarbour/cleap/tree/37a032fef949e798fc098280b687a3fdf3ee32d9) · [L13 and D29](DESIGN.md#requirements) · [Decision trace](trace/constructive-recursion.md)

## Decision

**Keep [Lean 4.36.0](../lean-toolchain) for production. Preserve L13 unchanged.** Keep D29, the empty classical exception list, stricter local axiom budgets and the existing CI gates. Continue the Lean implementation and [module migration](TASK-MODULES.md) on that pin. Review new stable releases under [integration rule 8](CHECKS.md#integration-rules).

This resolves the production choice in [I17, Stage B](TASK-I17.md). No exception for `WellFounded.fix` or `fixF` is approved, even for proofs. Keep reporting all stock dependency paths. The current L13 includes the narrowly scoped [I17B](TASK-I17B.md) provision adopted in [#366](https://github.com/trbarbour/cleap/pull/366). That provision permits investigation of a checked interpretation. Production adoption of a checker, a change to the audit or an extension to another version still requires Tim's decision.

**Next assignment.** Claude Code in the [foundations stream](STREAMS.md#foundations-and-upstream) should test the natural-number replacement below over the affected declarations, then classify the remainder. An independent reviewer should reproduce the evidence and try to invalidate it. Work in an isolated branch and worktree under `scripts/` and `doc/`. Record the exact base, candidate patch, toolchains and commands. Keep experimental cores, caches and replay outputs out of the production build. Coordinate with [I17C](TASK-I17C.md) and reuse its demonstration. No external communication is authorised.

## Why the distinction matters

[Lean 4.37](https://lean-lang.org/doc/reference/latest/releases/v4.37.0/) changed the logical implementation of well-founded recursion. The [source](https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/WF.lean) uses Choice both to assemble recursive results in `FixGraph.nonempty` and to obtain the result in `fixF`. The graph is single-valued. Uniqueness alone supplies no executable witness in the required type. The [compiler replacements](https://github.com/leanprover/lean4/pull/14892) preserve execution. They leave the logical dependencies of the checked declarations intact.

CLeaP uses Lean's bundled libraries, including arithmetic lemmas reached through `omega`. Avoiding explicit calls to the general operator in our own code cannot control those dependencies. Conversely, a tactic can run arbitrarily complicated search and still emit an elementary constructive proof. Judge the resulting term, its type and their transitive dependencies. Keep the actual dependency report, an alternative constructive proof, and the execution test as separate results.

## Start from the evidence already available

* [I17](reports/REPORT-I17.md) records the accepted 4.36.0 port. The 4.37.1 experiment is a different tree.
* [I17B](reports/REPORT-I17B.md) reports successful reconstruction of 16,640 newly affected declarations on its candidate relative to an earlier accessibility rule. [Independent review](REVIEW-I17B.md) reproduced the result and found five ways the proposed judge could miss a failure. The result is evidence for that snapshot. It does not qualify the judge to certify later changes.
* The [I17C candidate report at c5bb293](https://github.com/trbarbour/cleap/blob/c5bb293e2e3eeba03998c90320bcaddaaa7b230c/doc/reports/REPORT-I17C.md) reports that 16,581 of those 16,640 declarations reach Choice only through `Nat.strongRecOn` on 4.37.1. This is a dependency count. The restricted-kernel examples on 4.38.0-rc2 cover a smaller sample. Keep the different populations separate. Reconcile any later revision of [#373](https://github.com/trbarbour/cleap/pull/373) before comparing results.

## A. Check the smallest constructive alternative first

1. Reproduce one affected arithmetic theorem, an unaffected structural proof and a genuine use of arbitrary Choice. Show a path to Choice for the affected theorem through a specific library lemma. Record the actual proof term or its reproducible export. Include type dependencies. A count of lines containing `omega` cannot establish how many declarations depend on Choice.
2. On isolated candidates test I17C's proposal to implement `Nat.strongRecOn` with `WellFounded.Nat.fix` using the identity measure. Check the exact dependent type, recursion equation, assumptions of the implementation and its laws, and a client relying on the original reduction behaviour. Preserve the original signature. Identify any client requiring an extra rewrite. A successful proof after rewriting is a separate result from replaying the original proof unchanged.
3. On the I17B candidate, reconstruct and kernel-check the entire affected closure with only the reviewed natural-number implementation changed. Leave the general choice-based operator visible to the dependency walk. Compare with the unmodified candidate. Report exactly which of the predicted 16,581 now pass and explain every discrepancy. Test the same change separately in the restricted kernel, with its own inventory and per-root results. Label a modified Lean library explicitly. This experiment does not authorise shipping a fork.
4. Classify the remaining 59 predicted cases by first dependency, owner and role. Start with the reported theorems in `KicsLean.Legal` and `Cleap.Bridge.Graph`. Try structural induction, recursion on an explicit bound, or a natural measure with a proved decrease. For arbitrary fuel, prove how the bound suffices before claiming totality. Treat tools, tests, runtime definitions, instances and proof fields separately.
5. If arithmetic remains a significant source of failures, isolate the small set of shared arithmetic lemmas before replacing tactics project-wide. Compare supplying constructive lemmas with checking a certificate generated by search. Demonstrate one affected CLeaP proof within its old budget and a malformed certificate that fails. Avoid duplicating an entire standard library.

**Important boundary.** A choice-free implementation of a natural-number recursor is a candidate for proof infrastructure. It does not waive R6, change the permitted recursion schemes for generated programs or establish a constructive implementation for arbitrary well-founded relations.

## B. Keep the general foundations question open

Distinguish three possible results. Give each a named target kernel and an explicit list of assumptions.

| Result | What would establish it |
| --- | --- |
| A constructive proof of the same claim exists | Check a replacement proof of that claim, including the definitions giving its statement meaning. |
| This particular derivation can be interpreted constructively | Export the elaborated closure, justify the declaration mapping and check the reconstructed terms in the stated target. Identify any translated conclusion. |
| The restricted kernel itself supports the general operator | Realise the dependent operator and its propositional equations there within budget, or give a precisely scoped conservativity argument for the specified calculus. |

Investigate whether clients need definitional unfolding or only propositional equations. Try an interface for recursion on explicit data or a supplied bound and state exactly which clients it serves. For the unrestricted interface, examine I17C's search example. Distinguish a bare existential in `Prop` from a bound or witness carried in `Type`. Supplying extra data solves a narrower problem. Failure of the old `Acc.rec` construction proves no general impossibility. A successful replay into an older kernel does not settle the restricted-kernel question either.

## C. Make an independent check capable of saying no

Before treating a whole-tree result as a certificate, turn [review findings R1–R5](REVIEW-I17B.md#4-the-judge-and-its-controls) into mandatory failing controls. The verifier must discover its own roots, detect a missing theorem, compare changed statements and their referenced definitions, recompute the stock axiom sets and catch an unrecorded computation using Choice. Mutate each input separately. Include a second Choice path beside the proposed replacement and a hidden dependency body. Both must fail.

Reconcile the two proof-bearing instances and two tool findings in I17B §5. Account separately for generated types and definitions carrying proofs. Do not generalise the existing bundle policy or discard type and proof dependencies to make a comparison green. Preserve the reported independent-checker disagreement on the arithmetic example until explained or resolved, including the control without replay.

## When to reopen the pin

Return a report and trace with per-root stock and reconstructed results, a reproducible failing example for each unresolved class, the trusted components, and a recommendation. Prefer a released stock toolchain meeting all existing obligations. Retry when an upstream release or a checked local constructive replacement removes a demonstrated blocker, or when reviewed reconstruction evidence merits a separate decision under L13.

A retry is a compatibility trial. A production move still needs Tim's approval, clean and incremental agreement, unchanged semantic guarantees, the full audit and coverage checks, and CM1 on the candidate head. Follow [the upgrade controls](TASK-LEAN-4.37.1.md). If any obligation remains open, record it and keep 4.36.0. The rest of CLeaP can proceed.
