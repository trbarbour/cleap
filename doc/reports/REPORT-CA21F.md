# Report: step CA21F (when the two orders of the table are literally the same)

26 December 2026 · Claude for Timothy Barbour · Brief: CA21F in `doc/TASK-AGDA-CA21.md` · Trace [`doc/trace/CA21F.md`](../trace/CA21F.md) · Base `c48309a1` · Sources [`agda/clients/CA21F/`](../../agda/clients/CA21F), [`agda/test/refused/CA21F/`](../../agda/test/refused/CA21F)

## 1. Answer

**The order condition is also necessary.** At fuel f, the rows path after path are literally the table of all assignments **exactly if** every split that is paid for takes the first open key of the request (`Exact.sufficient`, `necessary`). CA20C had one half of this, for a stronger condition.

**No coverage is needed.** The brief allows the assumption that the request names every key that is drawn. The theorem holds for every tree, request, fuel and list of earlier decisions. If a paid split has a key that the request leaves out, the lists differ by themselves.

**So the equality can be decided without either list** (`literal?`). The decision looks at the paid splits only, and at none below the first wrong one it meets.

**CA20C's `Ordered` is the condition for all fuels** (`ordered-paid`, `paid-ordered`). One fuel is enough for it if the runtime's search is `exhausted` there (`once-ordered`).

Everything is in the verified core. No axiom, no change to earlier modules.

## 2. The condition

`Paid m ws f δ t` has one clause for each state of the search:

| At a split on `i` | Asked for |
| --- | --- |
| `i` was decided | Only the branch that is taken, with the same fuel |
| `i` is open and there is no fuel | Nothing. The path is halted here and has all its rows in one block |
| `i` is open and there is fuel | `i` is the first open key of the request, and both branches with one unit less |

`Ordered` differs in the second line: it asks for the whole tree. That is too much at small fuel. The review's three-bit example isn't `Ordered`, and its lists are equal at fuel 0 and 1 (`three-listed`, `not-ordered-needed`).

## 3. Why it is necessary

The proof follows the review's two rows. Take a paid split on `i`, while `j` is the first open key.

1. **The key is named.** If the request left `i` out, each row would stand on both sides of the split, and the table has no row twice (`named-split`).
2. **There is an inversion.** One consistent row has i = 1 and j = 0, another has i = 0 and j = 1. The table puts the first one earlier. The paths put the second one earlier. Both rows exist whatever the branches do, because failures and halted ends have rows as well (`inversion`).
3. **So `i` is `j`, and the table is cut in the middle.** The two sides of the split are the two halves, because rows on the two sides differ at `i` (`split-sides`). The same argument applies to each side.

Two general facts carry this, both without coverage: each row on a path is consistent (`sound`), and each consistent row is on some path (`reached`).

## 4. Controls

| Case | Equal? | Name |
| --- | --- | --- |
| The review's example at fuel 0, 1, 2, 3 | yes, yes, no, no | `three-said`, `three-listed` |
| A skipped earlier key, fuel 1 and 2 | yes, no | `skipped` |
| The skipped key last in the request, or decided before | yes | `mended` |
| The example with x decided: false, true | yes, no | `preset` |
| A key twice in request and plan | yes | `repeated` |
| Only failures, drawn out of order | no | `failures` |
| Any tree in a branch that never opens | yes, at every fuel | `never-opened` |
| A key missing from the request, before and after its split is paid for | yes, no | `uncovered`, `not-covered` |
| 64 keys, two draws | decided inside Agda, both ways | `wide-said` |

## 5. What the successes hide

One split on `y`, with `x` first in the request, at fuel 1.

| Below the split | Successful rows | Their values | The full lists |
| --- | --- | --- | --- |
| 7 and a failure | Same order | Same | Differ (`rows-hidden`) |
| 7 and 7 | Different order | Same | Differ (`values-hidden`) |
| 1 and 2 | Different order | Different order | Differ (`values-differ`) |

So neither the successful rows nor their values are enough to conclude the condition (`not-winners`, `not-values`). They are different losses: a failure removes one of the two rows of the inversion, and a constant result keeps both and makes them look alike.

`LaterFuel` and `HiddenByFailure` are refused files, each with an accepted twin.

**Tested by hand, not in CI.** Three faulty conditions were put into copies, each used in the definition and in the decision alike. Agda refused the proofs each time: the earlier decisions forgotten, the true side not looked at, and an unpaid split asked for the first open key.

## 6. Limits

- The theorem is about the **full** lists, with failed and halted rows. Section 5 shows that there is no such equivalence for the successes.
- It doesn't repair an order. Where the condition fails, CA20C's permutation still holds under coverage.
- The decision visits each paid split and looks for the first open key there. Nothing was compiled, counted or timed.
- Keys are fixed in the tree.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the three modules and the two refused files | Accepted, and refused with the messages they state |
| `agda/caf2/run.sh roots $(cat agda/ca21f/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base c48309a1e6ad5744a1ea54d5d133a3edde6903cf` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs the eight parts on the PR |

**Proved:** sections 1 to 3, for all cases. **Tested:** sections 4 and 5, by computation inside Agda. **Measured:** nothing.

## 8. Recommendation

1. **Offer `literal?` where a caller wants the lexicographic order,** and promise a permutation where it says no.
2. **Test the order on the full rows.** A test on the answers can't find every inversion.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
