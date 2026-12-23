# What can a Lean user conclude from a Choice dependency?

23 December 2026 · Proposal for discussion · [Investigation and demonstration](TASK-I17C.md)

A user audits a small arithmetic theorem proved by `omega`. On one Lean release the proof meets the user's axiom budget. After an upgrade the same script reports `Classical.choice`. The user wants to know whether the theorem still has a constructive proof and whether the *particular elaborated proof* can be translated into one. A successful translation answers both questions for an unchanged conclusion. A failed translation leaves the first open.

CLeaP's [L13](DESIGN.md) makes this a practical problem across many proofs. The useful upstream contribution would be a small reproducible example and a way to check the answer independently. [I17B](TASK-I17B.md) commissions the initial work. This note makes no claim that replay has succeeded.

## Why the checker version matters

[Lean PR #14892](https://github.com/leanprover/lean4/pull/14892) already explains single-valuedness of the recursion graph. Given two solutions to the same dependent recursion equation, well-founded induction shows agreement on predecessors. Function extensionality equates the two recursive arguments, so the step gives equal results. That establishes uniqueness. Constructing a solution and checking that clients use only the promised interface are further obligations.

The [4.36 definition](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/WF.lean) supplies the constructive solution by eliminating accessibility into data. In 4.37.1 that route still exists alongside the stock Choice-based definition. [Lean PR #13851](https://github.com/leanprover/lean4/pull/13851) restricts the recursor in [4.38.0-rc2](https://lean-lang.org/doc/reference/latest/releases/v4.38.0/). This supports checkers that discard proof terms after checking them. It also removes the route used by the earlier realisation.

A translation from a 4.38 proof to a kernel supporting the old rule would give evidence relative to that named foundation. It would leave open the strength of adding a recursion operator and its equation to the constructive fragment of 4.38 itself. Even a propositional equation needs an existence justification. An opaque postulate would add an assumption to the ledger.

## What to offer maintainers

Keep `#print axioms` as the account of the actual proof. Explore a separate, optional report with the source declaration and checker, the observed dependency paths, the target theory and checker, the checked conclusion and its assumptions, and the commands to reproduce the check. Distinguish an unchanged proposition from one interpreted through the translation. Report unsupported cases openly. A failed check proves no impossibility.

Start with a standalone tool. A command such as `#print constructive_axioms` is only a possible presentation if maintainers see demand. Ask three questions.

1. Which parts of the recursion interface should external checkers be able to rely upon across releases?
2. Would a reproducible translation and a separate report be useful outside CLeaP? Is there existing work to build on?
3. Can a primitive recursion operation with propositional equations preserve the proof-erasure goal, and what would justify its strength over the restricted constructive kernel? Treat this as a separate research question.

Prepare a concise Lean Zulip discussion with one success, one deliberate refusal, exact versions and limitations. Ask for feedback before suggesting a core change. If a feature emerges, follow [Lean's contribution process](https://github.com/leanprover/lean4/blob/master/CONTRIBUTING.md) with an RFC issue before any implementation PR. Suggested title — **RFC: Certified constructive replay of proofs using well-founded recursion**. Tim decides whether and when to send anything.
