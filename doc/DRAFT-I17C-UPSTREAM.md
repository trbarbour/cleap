# Unsent drafts for the Lean maintainers

23 December 2026 · **Not sent. Tim decides whether, when and what.** · [Report](reports/REPORT-I17C.md) · [Proposal](NOTE-WF-UPSTREAM.md)

Before sending: read lean4 issue 14977 ("Lean Kernel Logic renovation") and what else has been written about replay; publish the demonstration somewhere; run it on the newest release; and correct the versions below.

## Zulip

> **`omega`, `Classical.choice`, and `Nat.strongRecOn`**
>
> Since 4.37, `#print axioms` shows `Classical.choice` for most theorems proved by `omega`, because `WellFounded.fix` now takes its value from it. We understand why: with `Acc.rec` restricted to `Prop` in 4.38.0-rc2, the kernel never has to reduce a proof (#13851), and #14892 shows that the graph has one value. We don't want that back.
>
> We audit axioms in a library of about 100,000 declarations, so we looked at where the axiom comes from. Of 16,640 declarations that gained it on 4.37.1, 16,581 get it only through `Nat.strongRecOn`. Core already has a recursion on `Nat` without it:
>
> ```lean
> Nat.strongRecOn n ind := WellFounded.Nat.fix (fun n => n) ind n
> ```
>
> With that body and nothing else changed, 4.38.0-rc2 accepts `a < b → a + 1 ≤ b` by `omega` with `propext` and `Quot.sound`, and `n / 2 ≤ n` with `propext`. Is there a reason to prefer the general operator there?
>
> For what remains we tried something else: export a 4.38 proof with `leanexport`, put a constructive body in place of `WellFounded.fixF`, and have the 4.37.1 kernel check the same proof. It works for an `omega` theorem and for a dependent recursion. It refuses, as it should, a proof that uses choice a second time, and one that unfolds the stock body. The directory is self-contained and takes about a minute after downloading three toolchains: [link].
>
> Limits: these are examples on 4.38.0-rc2, not a claim about every proof. The count comes from the dependency graph. The replay is relative to 4.37.1's rule for `Acc.rec`. `nanoda` objects to the replayed `omega` proof, because of a projection from a structure in `Sort (max u v)`. And we don't know whether the general `WellFounded.fix` can be had without an axiom in 4.38. It would give unbounded search from a bare `∃ n, p n`, so we doubt it.
>
> Three questions:
> 1. Which parts of the recursion interface may external checkers rely on from release to release?
> 2. Would such a replay, with a report of its own beside `#print axioms`, be useful to others? Is there work to build on?
> 3. Could a primitive recursion with propositional equations keep the goal of erasing proofs, and what would justify its strength over the restricted kernel?

## Outline of an RFC, only if the discussion asks for one

The evidence supports two separate proposals. The first is smaller, and may need no RFC at all.

**A. `Nat.strongRecOn` without `Classical.choice`.** The problem: the axiom in most arithmetic proofs, though recursion on `Nat` doesn't need it. The change: one body, over `WellFounded.Nat.fix`. Its type is unchanged. What needs checking: the order of the files in `Init`, proofs that unfold it, compiled code, build time. Evidence: the cases "same kernel".

**B. RFC: Certified constructive replay of proofs using well-founded recursion.**

1. *Problem.* An axiom report describes one proof. It doesn't say whether that proof can be read without the axiom.
2. *Proposal.* An optional external tool with a report of its own: source declaration and version, the paths to the axiom, the target theory and checker, the conclusion, its axioms, and whether its statement is unchanged or interpreted. `#print axioms` stays as it is.
3. *Evidence.* Five replays, a control on one version, and refusals that each show a different fault.
4. *Not proposed.* A change of the kernel, an axiom, or a claim that a failed replay means there is no constructive proof.
5. *Open.* What the interface promises between releases; the strength of the general operator; pairs and quotients, whose universes changed as well.

**Credit.** Lean PR #14892 for the graph and its single value; Lean PR #13851 for the restriction and its reason; the authors of `lean4export`, `nanoda`, `con-leche` and `con-ron`, on which the demonstration rests.
