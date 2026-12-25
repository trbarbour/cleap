# Report: step CA16D (what must survive a list query that stops early)

25 December 2026 · Claude for Timothy Barbour · Brief [CA16D](../TASK-AGDA-AFTER-559.md#ca16d) · Trace [CA16D](../trace/CA16D.md) · Base `699aec0` · Sources [`agda/clients/CA16D/`](../../agda/clients/CA16D)

## 1. Answer

The client asks "is there a zero among the first n?" and, on yes, goes on to read the same list. **For each yes, what must survive is the decisions that this yes made and the fuel that it left.** The yes alone isn't enough. The route by which it was reached isn't enough either, and it isn't needed.

Checked in Agda, for any second reading and any runtime list unless a source list is named:

- **Kept decisions are enough** (`goes-on-as-one`, in [`Restart`](../../agda/clients/CA16D/Restart.agda)). Search the question alone, keep each yes with its decisions and spare fuel, and go on from there. The answers, their order and the status are those of the uninterrupted search, at every fuel.
- **The answers are a sum over routes** (`by-routes`, in [`ReadOn`](../../agda/clients/CA16D/ReadOn.agda)). An answer comes, for each route to yes, in the ways in which the list has the join of two parts: what the route read, and what the answer needs. It is one to one, with the same list of decisions at the end.
- **A client that keeps only the yes is wrong in a definite way** (`restart-splits`). It returns every right answer, and one more for each pair of a yes and a second reading that decided some choice in opposite ways.
- **For a source list that is the same number of answers as from a new list** (`as-if-new`). So keeping only the yes turns one shared list into two independent ones.

CA13G's `Observation` is used as it is. Nothing shared was changed.

## 2. The smallest failures

The expected answers are written by hand in [`Cases`](../../agda/clients/CA16D/Cases.agda), and Agda's evaluator computes the search. The client reads the first element after a yes.

| List | Bound | The program | Keeping only the yes |
| --- | --- | --- | --- |
| `(0 ⁇ 1) ∷ 0 ∷ fail` | 2 | 0, 1 | **0, 1, 0, 1** |
| `(0 ∷ []) ⁇ (1 ∷ [])` | 1 | 0, "no" | 0, **1**, "no" |

In the first list both heads lead to yes, by different routes. The restart mixes them. In the second list the answer 1 is simply wrong: the list that starts with 1 has no zero (`not-one`).

**Keeping the route doesn't repair it.** Both sides of `(0 ∷ 1 ∷ []) ⁇ (0 ∷ 2 ∷ [])` give yes by the same route. A client that keeps the route and starts again returns four answers for two (`by-route`).

## 3. The other controls

| List | Bound | Then read | Answers |
| --- | --- | --- | --- |
| `0 ∷ fail` | 2 | the first | 0 |
| `0 ∷ fail` | 2 | the first two | none: the second reading meets the failure |
| `1 ∷ 0 ∷ fail` | 2 | the first | 1 |
| `1 ∷ 0 ∷ []` | 1 | the first | "no", once |
| `fail` | 0 | the first | "no", since nothing is read |
| `fail` | 1 | the first | **none**, which isn't "no" |

## 4. Order, fuel, or only a bijection?

| Claim | Holds for | Theorem |
| --- | --- | --- |
| Same answers, order and status at every fuel | Stopping after the question and going on from the kept decisions; also showing the route or not | `goes-on-as-one`, `in-order-too` |
| One to one, with equal lists of decisions | The sum over routes, when the question reads without gaps | `by-routes`, `decided-as` |
| Exactly the ways that cost at most f are returned, cut or not | The same, for source lists | `within-fuel`, `program-price` |
| One to one, with equal lookups and equal price | Any first and second observation | `kept-part-≈`, `same-price-≈` |
| The order of the answers | **Not from the sum.** A sum over routes has no order | `Cases.Order` |

"Without gaps" (`Front`) means that each head is read to its end before the next cell. The zero test is of that kind (`route-front`). The second reading then passes over what was read without a new decision (`read-twice`).

With a gap the sum still holds, but the decisions can come in another order. To read the second element and then the first makes the same two decisions as to read both at once, in the opposite order and at the same price (`Cases.Gap`).

**Equal lookups settle the fuel.** [`Fuel`](../../agda/clients/CA16D/Fuel.agda) proves that corresponding derivations which agree on every lookup have the same price. That is a general fact about the trees. CA13G has the price only from equal lists. This lemma can be reused wherever a proof goes through `same-reading`.

After a yes, the first element costs nothing more: the route has read it already (`first-known`).

## 5. What this means for a client

- To go on inside one program, bind the list once and use `>>=ᵀ`. The decisions are then handed on, and nothing needs to be stored.
- To stop and go on later, keep a trace for each yes (CA13I's `traced`), never a set of Booleans.
- To tell the user which zero was found, show the route. It changes nothing in the search.
- **Unsafe:** to run the question as a search of its own, look at its answers, and start a second search on yes.

## 6. Alternatives rejected

| Alternative | Why not |
| --- | --- |
| Several parts for an answer inside `Observation` | The brief excludes it, and a sum from outside is enough |
| A proof for the zero test alone | The argument uses only that the first reading has no gaps, so it is stated for any such question |
| Equal lookups throughout | Enough for fuel, but it would lose the order of decisions, which holds here |
| Compare with a new list only | That doesn't say which answers are the wrong ones. `restart-splits` does |

## 7. Limits

- The order of the answers is proved for stopping and going on, and for showing the route. No order is stated for the sum.
- `restart` gives each search all the fuel that it needs. A restart that is cut isn't treated.
- The reference is the depth-first search with a fixed limit. The hybrid search keeps subtrees that wait for a higher limit. A stopped question would have to keep those too, and I didn't treat it.
- The translation of source lists is CA13G's, written by hand. No generator makes lists. Lists are finite.
- Storing traces has a cost in memory, one list of decisions for each yes. Nothing was compiled or timed.

## 8. Evidence

| Check | Result |
| --- | --- |
| `agda/scripts/check.sh`, clean checkout of the Agda files on the base | Exit 0 in 17.5 minutes on four cores. All seven parts passed. The group CA16D was found: six modules accepted, six refusals refused as expected |
| `agda/caf2/run.sh roots`, all six modules | Exit 0: all in the compatible core, reaching 45 (`State`), 50 (`ReadOn`), 28 (`Fuel`), 53 (`Source`), 54 (`Restart`) and 80 (`Cases`) modules. No `Strict` |
| Refusals, each with an accepted twin in the same file | Six: a restart as the program, a head from the list without a zero, a failure as "no", a zero past the bound, the route alone, the law of equal order across a gap |
| Trial merge with `main` at `0fd9d69` on a disposable copy: the live audit, and parts `studies1` and `studies2` | Exit 0. 289 core roots passed, these six among them, and CA16D's twelve files gave the expected results. The other parts weren't run there |

There are no postulates and no holes. All six modules are checked core.

**Replay**, from the repository's root:

```
nix-shell --pure agda/toolchain.nix --run 'cd agda && agda clients/CA16D/Cases.agda'
agda/caf2/run.sh roots clients/CA16D/{State,ReadOn,Fuel,Source,Restart,Cases}.agda
agda/scripts/check.sh
```

The smallest witness is `Cases.TwoRoutes.too-many` beside `right-answers`.

**Checked, computed, judged.** Every statement above that names a definition is checked by Agda. The tables of sections 2 and 3 are computed by its evaluator. The advice in section 5 is my judgement from them.

## 9. Recommendation

No shared change is needed. If a list client is built, take `read-on` as its form, and keep the first table of section 2 as its regression test: it fails for every design that forgets the decisions. A generator for lists stays a separate decision, as CA13G's report says.
