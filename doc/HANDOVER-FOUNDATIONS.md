# Constructive foundations and Lean upstream handover

> Resume independent foundations review in trbarbour/cleap. Read doc/HANDOVER-FOUNDATIONS.md on main, check what has landed since the checkpoint and look for an outstanding review PR before starting another.

**Update this file in every foundations review PR.** Advance the checkpoint, replace superseded findings, link the review and evidence, and record decisions, open objections and the next action. Distinguish what the reviewer reran from what the author reported. Keep pending work separate from merged decisions. Follow [the integration rules](CHECKS.md) with the single integrator when authorised to merge.

## Checkpoint

25 December 2026 · [main at b271ea46](https://github.com/trbarbour/cleap/commit/b271ea46354289a6ed5a77db227f3c08cf0e56d2) · through [I17E](reports/REPORT-I17E.md) and [its follow-up review](REVIEW-LEAN-THROUGH-430.md).

**Production stays on Lean 4.36.0. No foundations task is assigned.** The next compatibility trial should start from I17E and rerun on its own revision. No upstream message is authorised. This handover records repository evidence and earlier source inspection. Its author did not rerun Lean for this update.

On resuming, check [STREAMS](STREAMS.md), [the pin](../lean-toolchain), [architecture §§3, 6 and 9–12](ARCHITECTURE.md), L13 and D29 in [DESIGN](DESIGN.md), and [Tim's decision and trial criteria](TASK-CONSTRUCTIVE-RECURSION.md). Check newer reports and open PRs against the actual tree.

## Purpose and working agreement

Tim wants constructive mathematics and useful engagement with the Lean maintainers. Support their goal of eliminating proof-dependent kernel reduction. Investigate which recursion principles can survive with propositional computation rules and what justifies them. Claude Code implements and coordinates experiments. The reviewer independently checks arguments, source, experimental controls and the scope of conclusions. Give Tim concise recommendations with reasons, counterexamples and reproducible evidence. Challenge expedient compromises and revisit earlier conclusions when the evidence changes.

Keep production Lean architecture and the Cubical Agda study in their own streams. Bring back implications for shared semantics and proof policy. Tim decides changes to L13 or D29, the pin, adoption of a checker, external publication and contact with maintainers.

## Standing principles

- Report the full transitive axioms of the actual build, including types and bodies. Preserve stricter local pins. Correctness proofs permit at most `propext` and `Quot.sound`. The classical exception list is empty. Avoid opening `Classical`. L13's narrow provision for studying 4.37.1 replay grants no general waiver.
- Keep structural and axiom-free checks on generated computation up to declared rigid callees. Supply consumed witnesses, decisions and bounds as executable data in `Type`. Replaying a proof cannot clear a computational violation.
- Ask separately what this proof uses, whether its elaborated derivation survives a checked interpretation, whether the original proposition has a constructive proof, and what actually executes. A different proof can answer the third question. Failed replay leaves it open.
- Name the source and target theories, versions, revisions and trusted components. Compare conclusions through the definitions they use. Label interpreted statements explicitly. Independently derive coverage, check negative controls and retain failures. A dependency count alone cannot certify reconstruction.
- [NOTE-EQUALITY](NOTE-EQUALITY.md) records the discussion of judgemental proof irrelevance, UIP, equality reflection, witness extraction and univalence. Lean can identify proofs by conversion while their stored derivations have different provenance. For HoTT comparisons specify the type, its identity structure and the observations an equivalence preserves.

## What the investigations established

The counts below belong to [the experimental revision](../scripts/conservativity/revision) `1b95a1cf` and the respective candidate patches and inventories. They do not describe today's main.

| Evidence | Conclusion and limit |
| --- | --- |
| [I17B](reports/REPORT-I17B.md) and [review](REVIEW-I17B.md) | On 4.37.1 the older elimination of accessibility into data still works. The review reproduced removal of all 16,640 new Choice dependencies among 103,612 safe roots. The abstract substitution argument assumes a realised interface without a definitional computation rule. Actual stock clients require replay. The review found weaknesses in the original judge. |
| [I17C](reports/REPORT-I17C.md) and [standalone examples](../scripts/constructive-replay/README.md) | 4.38.0-rc2 restricts `Acc.rec` to propositions. Selected proofs replayed on 4.37.1 with additional interpretations for recursors, quotients and pairs. Preserve the reported `nanoda` objection on the arithmetic replay and its separate projection control. This route uses the earlier foundation. |
| [I17D](reports/REPORT-I17D.md), [independent review](REVIEW-I17D.md) and [decision review](REVIEW-LEAN-THROUGH-399.md) | Using `WellFounded.Nat.fix` for `Nat.strongRecOn` confirmed I17C's 16,581 predicted cases plus three more in a wider 4.37.1 inventory of 103,717. Choice counts fell from 20,074 to 3,490. Distinguish frozen proof replay, recompilation and restricted-kernel RC checks. [PR #397](https://github.com/trbarbour/cleap/pull/397) addresses local uses. |
| [I17E](reports/REPORT-I17E.md) and [evidence](../scripts/nat-recursion/evidence/counts.txt) | The revised judge derives expected modules from sources, compares whole declarations and follows changed dependencies. No audited claim in the 4.37.1 comparison reaches an unresolved difference. The RC comparison remains incomplete. These are experimental checks. Production policy is unchanged. |

## Open questions and next actions

1. **A future stable-version trial.** Reproduce the comparison on the candidate. The RC snapshot covered 707 of 724 modules. Restore the 17 missing modules and investigate 727 claims over six changed matchers and `Quotient`. These are unresolved comparisons, not failed theorems. Revisit the 51 extra `propext` dependencies through `Nat.succ_ne_zero` and the remaining port controls in [I17E §§5–7](reports/REPORT-I17E.md). Require the [full upgrade checks](TASK-LEAN-4.37.1.md) before recommending a move.
2. **General recursion.** Can the restricted constructive kernel realise the dependent operator? If an opaque primitive with a propositional equation is proposed, specify the base theory and prove the claimed conservativity separately. Uniqueness alone supplies no inhabitant. Examine whether unique choice for inhabited subsingletons suffices both to assemble predecessor functions and to select the graph value, and what strength that principle adds. I17D derives unbounded witness search from the operator's type alone. This leaves non-definability open. Distinguish external totality from internally provable totality.
3. **Upstream discussion.** Recheck [Lean #14892](https://github.com/leanprover/lean4/pull/14892), [#13851](https://github.com/leanprover/lean4/pull/13851), [#14977](https://github.com/leanprover/lean4/issues/14977) including Bas Spitters' proposal, its [Zulip continuation](https://leanprover.zulipchat.com/#narrow/channel/621470-lean4lean/topic/Lean.20Kernel.20Renovation/with/643092334) and [axiom-0 #17](https://github.com/borjamoskv/axiom-0/pull/17). The Zulip follow-up still needs review. Refresh the [proposal](NOTE-WF-UPSTREAM.md) and [unsent draft](DRAFT-I17C-UPSTREAM.md) before any approach. Lead with the measured natural-number change, separate the general question and credit prior work. Give Tim exact public-safe examples and limitations for approval.
