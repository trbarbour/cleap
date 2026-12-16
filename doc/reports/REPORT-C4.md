# Report: step C4 (parallel search), first slice

16 December 2026 · brief: `doc/TASK-C4.md` · design: `doc/DESIGN.md` D25, D33, L7; `doc/REVIEW-D23-25.md` question 7 (accepted); `doc/REVIEW-39-53.md` §5 · code: `KicsLean/Parallel.lean` (new) · tests: `Cleap/Tests/Parallel.lean` (new) · design advice from Fable (no escalation)

The slice is done: P1 to P6, with every test of the brief. The headline results:

> **Completion order is unobservable** (`parSearchAt_schedule`). For any two completion orders, a parallel round gives the same answers up to order, the same flags and the same node count. On a four-worker query, all 24 orders give the same counts as the sequential round (`all_orders`).

> **Parallel search agrees with breadth-first search** (`parSearchAt_agrees`). When neither the parallel round nor the sequential round at the same budget stops for budget, their answers are permutations of each other, and their flags and node counts are equal. So the bag, counts included, is the same (`parSearchAt_bag_eq`), and REVIEW-39-53's five rows come out 1, 2, 1, 2, 4 through a parallel round (`rows_parallel`). This closes TRACE's G7 for this pair of strategies.

> **The version with `Task.spawn` is the model** (`parRoundTasks_eq`, `propext` only).

Every theorem depends on at most `propext` and `Quot.sound`, and the axioms are pinned.

## 1. Status

| Criterion | Status |
| --- | --- |
| Every check of `doc/CHECKS.md`; axioms pinned | Met |
| P1–P6 and their tests; starvation exhibit; shared-counter control | Met |
| TRACE §26 (and the D25 and L7 rows); this report | Met |

## 2. Findings

### 2.1 The key lemma: a finished breadth-first run is its queue's subtrees

`bfs_trace` says that if a breadth-first run doesn't stop for budget, every subtree in its queue lies within the remaining budget's depth (`Full`), and the run is the record of a permutation of those subtrees' nodes. With the record in closed form (`recordAll_closed`: answers, flags, nodes of any node list) and the tree cut at depth `d` (`visited_levels`: the subtrees of a queue are the levels above `d` and the subtrees at depth `d`, up to order), agreement reduces to a permutation of node lists (`nodes_agree`). The same lemma would compare breadth-first search with depth-first search or any other complete traversal.

### 2.2 A deterministic split can starve a branch

On a lopsided tree with nine nodes, the sequential round at budget 9 finishes, but the even split gives the deep branch 4 of the 7 nodes it needs, so the parallel round stops for budget (`starved`). The flags say so, and no absence is claimed. Twice the budget finishes with the sequential counts. That is why P5 takes both premises, and why no fairness is claimed (REVIEW-39-53 §5: "specify eventual growth if promising fairness"). Not proved: any bound such as "a budget of `k` times the sequential one suffices"; with even shares, it would need a bound on how unequal the subtrees are.

### 2.3 The rejected alternative is order-dependent

A budget counter shared by the workers in completion order (D25's rejected alternative) gives the bag `{0, 1, 1, 2}` when the deep branch runs first and `{3, 0, 1, 1}` when the leaf runs first, at the same budget (`shared_counter_depends_on_order`).

### 2.4 Trust in tasks

`(Task.spawn f).get = f ()` holds by definition in the kernel, so the version with tasks is the model by `rfl` up to `List.map_map`. That the compiled runtime's tasks compute the same is Lean's usual runtime trust, the same as for any compiled definition; no axiom is added.

## 3. Gaps

- One fork level per round; recursive forking, work stealing and parallel `searchRounds` are later slices.
- The first-answer query with cancellation is a separate `IO` API (D25), not started.
- No speed-up measured or claimed.
- Capsules over a parallel schedule: the bag equality (`parSearchAt_bag_eq`) is per round; a `capsuleCounted` over parallel rounds would need the accumulation across rounds (C2's `Refining.search_stable`) restated for the parallel schedule.

## 4. Next

C3 (theory atoms inside the search) changes the core constraint type and the search node, and needs Tim's decision. Its design options are written up separately for him.
