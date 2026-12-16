# Report: step C3b (pruning at guards, with the solver credit threaded)

16 December 2026 · plan: Fable's advice after step C3a (there is no TASK brief; this report records the plan) · design: `doc/DESIGN.md` D37, D14, D12 · code: `KicsLean/BranchPrune.lean` (new), `KicsLean/BranchSearch.lean` (per-branch lemmas extracted, statements unchanged) · tests: `Cleap/Tests/Prune.lean` (new) · trace: `doc/TRACE.md` §32 · preceded by the K12 fix (PR 69, `doc/reports/REPORT-C3a.md` §5)

> **A refuted branch is dropped at the guard, and nothing is lost.** `searchP` checks a child's exact store when it is created and drops it when every solver leaf is closed. A refutation is sound (`refute_sound`, from `closed_no_truth`), so the child that a valuation follows is always kept, and step C3a's four properties hold unchanged for the pruned search (`searchP_sound`, `searchP_covers`, `searchP_witnessed`, `searchP_exhaustive`).

> **One credit for a round.** The credit is carried beside each branch, split among children, and spent at guards and at leaves; the fuel handed to the solver over a round is at most the credit (`searchP_spent_le`). `searchB` gives every leaf the whole credit and has no such account.

> **Nothing changes without atoms** (`searchP_noAtom`): on a term without atom guards the pruned round is `bfs`, answer for answer and flag for flag, with no solver work.

Every theorem depends on at most `propext` and `Quot.sound`, and the axioms are pinned.

## 1. Plan and status

Fable's plan, in its stop order. All met.

| Item | Theorem or test | Axioms |
| --- | --- | --- |
| Refutation is sound | `refute_sound` | pQ |
| P1 soundness of instances | `searchP_sound` | pQ |
| P2 coverage of candidates | `searchP_covers` | pQ |
| P3 presence | `searchP_witnessed` | pQ |
| P4 exhaustive rounds hold only witnessed candidates | `searchP_exhaustive` | pQ |
| PA1 without atom guards, `bfs` with no solver work | `searchP_noAtom` | pQ |
| Work account | `searchP_spent_le` | pQ |
| A zero slice checks nothing at guards | `searchP_slice_zero` | propext |
| Tests (slice C3.2 of `doc/REVIEW-55-61.md`) | `Cleap/Tests/Prune.lean` | |

pQ = `[propext, Quot.sound]`.

## 2. What was built

- **A generic engine.** `gbfs` is breadth-first search over any node and result type, with four laws proved once: an invariant (`gbfs_inv`), a weight bound (`gbfs_weight`), coverage (`gbfs_covers`) and a simulation (`gbfs_sim`). `bfs` is an instance (`bfs_eq_gbfs`, no axioms). `bbfs` is left as it was, as the reference.
- **Nodes carry credit.** A frontier node is `Branch × Nat`; the branch record is unchanged (K4).
- **Children.** A node's credit is divided among its children by step C4's `split` (larger shares first). A child with a non-empty log pays `min slice share` for `refute`; a refuted child is dropped and sets no flag; a kept child carries the rest of its share. The check runs on every kind of child (posted atom, assumed binding, narrowed choice), so a binding that closes the store prunes too (`p_b4rev`).
- **Leaves.** `searchP` labels each value leaf with `leafLabel` at the credit left on its branch, and computes `undecided` at the end, as `searchB` does. Its result reports `spent` (fuel handed to the solver) and `calls`.
- **Reuse.** Step C3a's per-branch arguments are now lemmas (`branch_sound`, `covers_step`, `branch_instance`, `branch_witnessed`), used by both searches.

## 3. Findings

- **Coverage needed no new idea.** P2 is step C3a's induction plus one case: the child a valuation follows holds, so no fuel refutes it (`refute_sound`), so `prune_keep` keeps it. No proof wanted satisfiability inside `Valid` or a sticky flag (Fable's stop conditions).
- **The account needs no refund.** The weight `spent + answer credits + frontier credits` never grows (`pvisit_weight`, `gbfs_weight`); leaf fuel is bounded by the answer's credit. Unused solver work inside `solveW` is not refunded.
- **The credit policy matters.** Results are sound and complete at every credit, but how much is decided depends on the policy. With the tagged siblings at credit 10 and slice 5, each branch spends its whole share at its guard and the leaves have nothing left: both candidates are unresolved (`b6_starved`); at credit 40 both are witnessed (`p_b6`).
- **Pruning saves nodes.** B2 takes 2 nodes instead of 3 (`p_b2_fewer`); a contradiction ahead of a choice of eight takes 2 instead of 11 (`p_wide`, `p_wide_nodes`). No timing was taken.
- **No cross-search equality under budgets.** Pruning frees node budget, so `searchP` and `searchB` can differ at equal budgets on atom terms; PA1 is stated only for terms without atom guards.
- **Calls and fuel per test** are in the rows of `Cleap/Tests/Prune.lean` (last two fields), for Q9.

## 4. Deferred

Caching or extending the store along a path (REPORT-C3a §3.6); refunding unused solver work; a smarter credit policy (for instance keeping a reserve for leaves); replay across rounds and parallel rounds (C3c); the surface and the generator (C3d). Fable advises a design review before the C3c brief (D23's suppression rule must not be reused; replay needs coverage proved first) and before the C3d brief (REPORT-C3a §5).
