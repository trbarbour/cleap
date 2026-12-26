# Report: step CA20C (total assignments and path completions)

26 December 2026 · Claude for Timothy Barbour · Brief [CA20C](../TASK-AGDA-CA20.md) · Review [after #653](../REVIEW-AGDA-AFTER-653.md#a-limit-on-the-order-of-completions) · Trace [`doc/trace/CA20C.md`](../trace/CA20C.md) · Base `790d90cb` · Sources [`agda/clients/CA20C/`](../../agda/clients/CA20C), [`agda/test/refused/CA20C/`](../../agda/test/refused/CA20C)

## 1. Answer

**Yes, for every plan of CA19B.** When the search is exhausted, the satisfying total assignments correspond one to one to the answers' positions, each paired with one of its consistent completions (`satisfying≅occurrences`). Both maps are given and proved inverse, and both keep the assignment. The same holds with the derivations of the tree (`satisfying≅derivations`).

**At every fuel the assignments split into three classes: successful, failed and stopped** (`partition`). No extra evidence is needed. The first two classes already have their final result, and a stopped assignment is one whose own path has more open draws than the fuel (`stopped-by-price`).

**The two lists of assignments are always a permutation of each other** (`permutation`). **They are the same list if every open draw takes the first open key of the request** (`literal`). The review's three-bit example fails that condition, and its list is in none of the six orders of the keys.

Everything is in the verified core. No axiom, no choice, no change to earlier modules.

## 2. The contract

A request is a word of keys `ws` with the decisions `δ` made before. A total assignment is a row of bits for `ws` that is `Consistent` (CA18D): it agrees with `δ`, and equal keys have equal bits. `result-under` says what a plan returns under an assignment. It mentions no tree, search or fuel.

| Condition | Needed for | Meaning |
| --- | --- | --- |
| `Asks-only m ws δ p` | Sections 3.1 to 3.4 | Each key of the plan is in the request, or was decided before |
| `Exhausted (status (search f δ (tree p)))` | 3.1 | Enough fuel. The caller reads it off the search |
| `Ordered m ws δ t` | 3.5 | Each open draw takes the first key of `ws` that is still open. It implies that the tree is covered |

The brief asks for distinct requested keys. **They need not be distinct**: a key that is requested twice adds no assignment. Presets, repeated keys in the plan, guards and unused variables are all covered.

## 3. What is proved

| | Statement | Name |
| --- | --- | --- |
| 1 | Satisfying assignments ≅ answers' positions with completions, for each row and result | `Match.satisfying≅occurrences`, `satisfying≅derivations` |
| 2 | At any fuel each consistent row completes exactly one end of the search, and this end is the row's own fate | `Partition.place`, `own` |
| 3 | Three classes; the first two have the final result; the third is empty if the search is exhausted; its exact price | `Match.partition`, `won-result`, `lost-result`, `none-stopped`, `stopped-by-price` |
| 4 | The completions, end after end, are a permutation of the table of assignments, and neither list repeats a row. The numbers add up, stopped and failed ends included | `Order.permutation`, `by-path-once`, `assignments-once`, `counted` |
| 5 | Under `Ordered` the lists are equal, at every fuel and with any guards | `Order.literal` |
| 6 | The label of each row, successful with its result, failed or stopped, goes with the row in both lists | `Order.labelled` |

**The bridge to the runtime is `Ends.searched`.** It is about `Kics.Runtime.search` itself, for every tree, decisions and fuel. `ends` lists how each path ends, with the open bits it drew. The search's outcome is read off that list. The completions are CA19B's `completions`, solved by its store from the decisions along the route.

`Ordered` holds for every fixed word that is asked for in its own order (`block-ordered`), and for CA19B's conditional draw with **any** guards (`conditional-ordered`). CA19B's `table` was for none.

## 4. The three-bit example

Draw `x`, then `y` after false and `z` after true.

| List, rows `xyz` | |
| --- | --- |
| Path after path | `000 001 010 011 100 110 101 111` |
| Lexicographic | `000 001 010 011 100 101 110 111` |

`three-tables` computes both. `no-priority` refutes equality for all six orders of the keys. `three-permutation` is the theorem's permutation, and `moved` runs it: the row `110` has index 5 in the first list and 6 in the second. A caller that asks for the next row or for a rank can tell the difference.

**It isn't enough that each path draws its keys in the order of the request.** `skipping` draws `x` and then `z`, while `y` is still open, and its lists differ (`skips`). With `y` last in the request they agree. This is the smaller warning: one fixed word and one unused key.

## 5. Two orders that are easy to confuse

- **The order of the paths** is the search's. It is the same whatever happens to the assignments. In the example both tables meet the paths first in the order 0, 1, 2, 3 (`projections-agree`).
- **The order of the assignments** is finer. In the lexicographic table paths 2 and 3 alternate: 2, 3, 2, 3 (`numbers`).

**With a constant result neither shows.** `sevens` has four answers, all 7, and eight assignments. The list of results is the same in both orders (`order-unseen`). The theorem still gives each assignment its own position (`third`), because the correspondence is about positions with routes, not about values.

## 6. Controls

| Case | Result | Name |
| --- | --- | --- |
| All three classes in one search | At fuel 2, four rows failed, two succeeded, two stopped. At fuel 3 one of the stopped rows fails and one succeeds | `mixed-at-two`, `mixed-at-three`, `prices` |
| A preset | Half of the table, for one unit less | `preset` |
| A key twice in plan and request | Two assignments, not four | `repeated` |
| An unused key | Two paths with two completions each | `unused` |

| Wrong account | Refuted by |
| --- | --- |
| The lists are literally equal | `not-literal`, `LiteralOrder` |
| Drawing in the request's order is enough | `skips`, `SkippedKey` |
| The request may leave out a key that is drawn: then one row completes two paths | `not-uncovered`, `KeyLeftOut` |
| A stopped assignment failed | `not-stopped-fails`, `StoppedAsFailed` |
| The value identifies the path | `ValueForPath` |

The names in capitals are refused files, each with an accepted twin.

**Tested by hand, not in CI.** Six faults were put into copies, and Agda refused the proofs each time: the two sides of a draw exchanged, a decided key charged, the true side listed first, a stopped path called failed, a failure charged, and the first open key skipped.

## 7. Limits

- **`Ordered` is sufficient.** I did not prove that it is necessary.
- `permutation` relates the positions of each row, as CA15A's `Reorder` does. It is not a function on numbers for the whole list. `at` gets the number from it.
- Completions are listed, so a table has 2 to the number of open keys as its length. This is a specification, not a way to count. CA19E counts.
- Plans are finite, and their keys are fixed in the source. Nothing was compiled or timed.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the six modules and the five refused files | Accepted, and refused with the messages they state |
| `agda/caf2/run.sh roots $(cat agda/ca20c/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs the eight parts on the PR |

**Proved:** section 3, for all cases. **Tested:** sections 4 to 6, by computation inside Agda. **Measured:** nothing.

## 9. Recommendation

1. **Promise callers a permutation.** Promise the literal order only where `Ordered` was proved, or name the list by its own order, `by-path`.
2. **Keep positions, not values,** wherever assignments are matched with answers.
3. **Change nothing shared.** `Ends` is the part another client could use first.

No decision of Tim's is needed for this step to land.
