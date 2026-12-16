# Review: step C3, theory atoms inside the search

16 December 2026 · Written by Claude for Timothy Barbour · Doc only: a design debate for Tim's decision. Nothing here is built. Context: `doc/DESIGN.md` D13, D14, D24, D36, Q8; `doc/TASK-C1.md` (deferred units); `doc/reports/REPORT-C1.md`, `REPORT-C1b.md`, `REPORT-C2.md`, `REPORT-C4.md`.

## Why a decision is needed

Today theory atoms (linear integer constraints, `KicsLean/Linear.lean`) attach to a **query**, outside the search. The bridge (`Constrained.lean`, `ExactStore.lean`) checks them against each answer after the search finishes. Inside the search, `Constraint.atom (a : Unit)` is a stub. `checkConstraint D (.atom _) = .bad` (`Search.lean:178`), `Constraint.holds σ (.atom _) = false` (`Meaning.lean:134`), and about ten proofs discharge the case vacuously (`Accumulated`, `Agreement`, `Completeness` ×3, `Goodness`, `Products`, `RigidProofs`, `Sorts` ×2).

So a program can't say `x ≤ y &> …` in logic code. A branch whose atoms are unsatisfiable is explored to the end instead of being pruned. And `Flags.undecided` has no producer inside the search.

C3 puts atoms into `guard`. It changes the core constraint type, and possibly the search node, which most proved search code depends on. DESIGN D13 sketches a `Branch` node (map, atom log, solver caches) that does not exist. C4 (parallel search) is done, and C5 (more theories) is better after C3, so C3 is the next unit and it waits on this decision.

## The questions

| # | Question | Options | Recommendation |
| --- | --- | --- | --- |
| 1 | The atom payload | (a) a fixed first-order payload, the linear integer atom over IDs (`Lin ID`), with a theory tag for later theories. (b) An open registry: a tag plus untyped first-order data, decoded by registered theories. (c) Lifted types parametrised by a constraint type. | **(a)**. It stays in `Type` (D13), and every proof that cases on `Constraint` sees a concrete payload. (b) needs a decoder trusted per theory; (c) was rejected in D13, since it closes each program's set of theories. A new theory adds a constructor of the payload type, at the cost of re-checking the proofs that case on it. |
| 2 | Where a branch keeps its atoms | (a) D13's `Branch` node: a map plus an atom log. (b) In the decision map: a guard `g` with atom `a` records `(g, .atom a)`, so the search node stays a `DecisionMap`. (c) Not kept: atoms are collected from the path when an answer is reached. | **(b)**. A guard's ID is unique, so the entry is well defined. `probe`, `children`, `bfs` and every search theorem keep their types; only `Decision` gains a constructor. (a) changes the node type under most proved search code. (c) can't prune inside the search, so it repeats today's query-level design. |
| 3 | When the solver runs | (a) Lazy: at answers, as the bridge does now. (b) Eager: at each atom guard, with the per-branch budget (D14). (c) Both: a cheap check at each guard, and the full check at answers. | **(c)**. Use the checked steps of C1 (`derive`, `split`, `close`, `model`), and C1b's work account (`solveW`). A guard closes its branch only with a checked certificate. Anything else keeps the branch and marks it unresolved. |
| 4 | What an unresolved branch does | (a) It is kept and sets `Flags.undecided`. (b) It is dropped. | **(a)**, as D14 and D36 already require. A branch is never closed without a certificate. This gives `Flags.undecided` its first producer in the search, and with it the capsule's undecided case (D24). |
| 5 | The meaning of a map with atoms | `σ ⊨ D` also requires every atom entry to hold under the valuation read through the map, using C1b's exact store (`exactStore_law`) for the Peano part. | Do this. The soundness theorem (`search_answers`) and the coverage theorem keep their statements: an answer's instance satisfies the map, so it now satisfies its atoms too. |
| 6 | The user's surface | (a) Lifted comparisons (`x ≤ y` on `N`) produce atom guards. (b) An explicit combinator, `atom! (x ≤ y) &> e`, first. | **(b) first**. It avoids generator changes until the theory side is proved. (a) is a later slice in the generator (an E-unit). |

## What it costs and what it buys

- **Cost.** One constructor in `Constraint` and one in `Decision`. The ten vacuous cases become real cases. `checkConstraint`, `holds`, sorting (`Sorts`, `SortedSearch`: an atom's IDs must have the number sort) and scoping (`GuardOK`) each gain a case. The audit pin and some tests change. This is several PRs: payload and meaning first, then checking at guards with pruning, then producing `undecided`, then the surface.
- **Buys.** Constraint logic programming proper (L12): atoms inside logic code, pruning by checked certificates, and an honest `undecided` flag. It also prepares the projection work of Q8 for capsules with outer links.

## Risks

- **Completeness theorems (E, U)** assume a guard's only effect is bindings. An atom guard that is consistent but unproved must keep its branch. So completeness holds only modulo unresolved branches. The exhaustive-implies-complete statements stay true, because exhaustive now also requires no `undecided`.
- **Sort safety (D28)**: an atom over an ID of pair sort must be rejected statically. That is the same check as W7 in C1b.
- **Exponential solver work** is bounded by C1b's single account per branch. Parallel rounds (C4) would split it like the node budget.

## Decision requested

Approve the recommended column (payload (a), atoms in the map (b), lazy plus eager checks (c), unresolved kept (a), map semantics with atoms, explicit combinator first). Or choose another option per question. Once decided, the first PR is the payload and the meaning (questions 1, 2, 5), with the vacuous cases made real.
