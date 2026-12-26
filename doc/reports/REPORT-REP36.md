# Report: step REP36 (how many nodes are enough?)

26 December 2026 · Claude for Timothy Barbour · Brief [REP36](../TASK-LEAN-AFTER-654.md) · Base `790d90cb` · Lean 4.36.0 · New module `Cleap/Bridge/REP36Budget.lean` · Tests `Cleap/Tests/REP36Nodes.lean` · Trace [REP36](../trace/REP36.md)

## 1. Answer

**The text of a program gives a node budget that always suffices**, for every program of [REP31](REPORT-REP31.md)'s language and every fuel (`nodes_enough`). It covers posted equalities too, so I met no obstacle within the language. The runtime never reports more nodes than the bound, whatever its budget (`nodes_visited`).

**REP31's count no longer has a premise about the run** (`count_nodes`). Fresh labels and a result that is read remain premises. Both are checks on the source.

**The bound is exact for programs that ask everything**, and far too large for programs whose guards exclude most paths: 46 nodes for a run that visits 6.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. The bound

Each step of the search gives an entry to a choice that had none. A draw asks one choice, and a guard adds one entry or more. No choice gets a second entry. So the choices that are still open bound the work below a node, whatever the size of the term.

A tree that asks choices with `a`, `b`, `c`, … alternatives has `1 + a·(1 + b·(1 + c·(…)))` nodes. A program may ask them in any order, and it is worst to ask the largest first (`most_ge`). `most` is that number. For `k` bits it is `2^(k+1) - 1`.

| Theorem | What it says |
| --- | --- |
| `within_takes` | A term that asks only for choices of a world takes at most `most` of those that are open |
| `takes_or` | An alternative costs one node and the work of its two sides |
| `need_takes` | So for a program: alternatives at its head add, and a `let` hands its draws on. Below any other head all draws are taken together |
| `takes_done`, `takes_nodes` | These bounds are bounds on the runtime's own search. Failed nodes, cuts and steps of guards all count |

**Why not a bound that walks the term?** The translated term repeats a shared expression at each use, and it grows with fuel. Such a bound would charge a shared draw several times. The bound here reads only the numbers of alternatives, and it is the same at every fuel.

## 3. Bound and observed work

All rows are checked by Lean. Fuel is 1, and the budget is the bound.

| Program | Bound | Nodes | Answers |
| --- | --- | --- | --- |
| A literal | 1 | 1 | 1 |
| One shared draw, read twice (`shared`) | 3 | 3 | 2 |
| Two unknown bits differ | 7 | 7 | 4 |
| A draw of three, then a bit (`down`) | 10 | 10 | 6 |
| The bit first (`up`) | 10 | 9 | 6 |
| Three bits, always `true` (`three tt`) | 15 | 15 | 8 |
| Three bits, always refused | 15 | 15 | 0 |
| Two alternatives at the head (`head`) | 18 | 18 | 10 |
| The same two behind a match (`inner`) | 94 | 18 | 10 |
| One of two bits isn't read (`unreadS`) | 7 | 3 | 2 |
| Three equalities, the last refused (`neverS`) | 7 | 3 | 0 |
| REP31's example with an alias (`fixedS`) | 46 | 6 | 3 |

**One node short.** For the literal, `shared`, two bits, `down`, `head` and the program that is always refused, the run is cut with one node less (`tight`, `same_work`, `branches`).

**Few answers don't mean a small budget** (`same_work`). A program with one value visits 15 nodes, and so does one without any answer.

**Six generated queries** need at most seven nodes at every fuel (`queries`), by REP31's proof that they are translations.

## 4. Where the bound is loose

* **Guards.** The bound doesn't know what a guard excludes. A better one would have to follow the equalities, which is most of the search itself.
* **Alternatives behind a match.** No path uses both branches, but the bound takes the draws of both together, 94 for 18. At the head of a program they are added. The same argument should work for a match on a draw, since the search decides the draw first. I haven't proved that.
* **Unread draws** are charged as if they were asked.

## 5. What isn't proved

* **Not the least budget.** The bound is exact in the rows above that say so, and no theorem says for which programs.
* **One round.** Later rounds have budgets of their own.
* **Whether freshness is needed.** It is a premise of the proof. I have no example where a reused label breaks the bound.
* **Nothing about the generator**, and nothing outside the language. An unknown number has no last alternative, so its tree has no such bound.

**This doesn't use REP35**, which removes the premise of fresh labels. Both start from the same base. Once both have landed, a short corollary should join them, and then REP31's count has one premise left: the result is read.

## 6. Recommendation

Use `nodes` where a proof needs a run that wasn't cut. Don't use it as the default budget of a command: it grows exponentially with the draws, also where the search is small. I propose no change to the library.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,302 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations audited), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP36Nodes
```

Both modules are registered as examples, by their own entry files. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.
