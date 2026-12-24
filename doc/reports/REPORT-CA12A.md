# Report: step CA12A (answers by increasing price)

24 December 2026 · Claude for Timothy Barbour · Brief [CA12A](../TASK-AGDA-AFTER-488.md#ca12a) · Review [through #488](../REVIEW-AGDA-THROUGH-488.md) · Trace [`doc/trace/CA12A.md`](../trace/CA12A.md) · Baseline `358a91a1` · Sources [`agda/clients/CA12A/`](../../agda/clients/CA12A), [`agda/test/refused/CA12A/`](../../agda/test/refused/CA12A), [`agda/ca12a/`](../../agda/ca12a)

## 1. Answer

**The search by layers returns the same occurrences as the depth-first search at every fuel, each once, cheapest first.** Answers of one price come from left to right in the tree, which is their depth-first order. The status is the reference's. All of this is proved for every finite tree and any decisions made before the search, in the verified core.

**Raising the budget only adds answers at the end.** The search keeps the subtrees that the budget left over, and can go on from them without a new start. The depth-first search has neither property.

**Order costs memory.** Over a whole result both searches look at the same number of nodes, which is proved. But a layer can hold up to twice as many subtrees as the one before, and a complete tree of height h has one of 2^h. So this is a scheduler for clients that want cheap answers first, and no candidate for the default engine.

Nothing was compiled or timed.

## 2. The search

`Layers` is the whole program. A layer is a list of subtrees, each with the decisions of its own path.

1. `settle` follows the choices that are already decided, to an answer, a failure or an open choice. That is free.
2. An answer is returned. An open choice sends both sides to the next layer, each with its own new decision.
3. `sweep` does this for a layer from the left, which is the rule for ties. `layers f` does it for the prices 0 to `f`, and stops earlier if nothing waits.

The root isn't looked at again, and nothing is sorted. The result is the answers and the layer that still waits. `ranked` turns that into an outcome: `exhausted` when nothing waits, `cut` otherwise.

## 3. What is proved

`readˡ` gives the derivation behind a returned position.

| Requirement | Statement | Name |
| --- | --- | --- |
| Soundness | `readˡ` has a derivation for every position, with price at most `f` | `readˡ`, `paidˡ` |
| Coverage | A derivation with price at most `f` has a position at `f` that reads back as it | `boughtˡ` |
| Injectivity | Two positions with one derivation are the same | `read-onceˡ` |
| Nothing is lost | Derivations correspond one to one to returned positions and derivations behind waiting subtrees, together | `divided` |
| What waits is too dear | A derivation behind a waiting subtree costs `f + 1` and what it costs from there | `waiting-price` |
| Order | An earlier position has a smaller price, or the same price and a derivation further to the left | `by-price`, `nondecreasing` |
| Ties as in the reference | The depth-first search returns its answers from the left in the same sense | `depth-first` |
| Status | Equal to that of `search f` | `same-status` |
| Same occurrences | A bijection with the positions of `search f` that keeps the derivation | `as-depth-first`, `as-depth-first-read` |
| A larger budget | The old answers are the beginning of the new ones | `extended` |
| Going on | `resume g` after budget `f` gives the state of budget `f + g + 1` | `resumed` |

Equal values need no special care, since all statements are about derivations.

**The status is proved apart from prices.** `same-status` compares the two searches directly, layer by layer. No price occurs in it. This matters because all answers can be there while a failing part still waits.

**It is a provider in CA10E's sense** (`searchedˡ`) with CA11E's price (`searchedˡ-priced`), so what those steps prove for any such search holds here too. This includes the transfer to source derivations through one fixed translation.

## 4. Controls

| Case | Result |
| --- | --- |
| `deep`: a success under three choices on the left, one under a single choice on the right | By layers `[2,1]`, depth first `[1,2]`, both exhausted. So the lists differ in general (`lists-differ`). At fuel 2 both are `[2]`: the depth-first list then grows at the front |
| `again`: a key met again | `[0,3]`, exhausted at fuel 1. At fuel 0, with the key decided before, one answer |
| `sevens`: equal values at prices 1 and 2 | `[7]`, then `[7,8,7]` |
| `barren`: only failures | Cut at 0, exhausted at 1, no answers |
| `residue`: a success beside a branch that only fails | At 1, `[7]` and two waiting subtrees with their decisions, so cut. Going on by one exhausts it and adds nothing |

**Two wrong schedulers** differ from this one in one line. `Leaky` gives both sides the left decision. On `again` it returns `[0,2]`: it has lost an occurrence and made one up. `Turned` sends the right side first. Its prices don't decrease either, but its ties are the other way round.

Five refused files each have an accepted twin before the refused line: `SameList`, `NothingWaits`, `SiblingDecision`, `TieFromTheRight`, `BeyondTheBudget`.

## 5. Width and work

`Work` counts the nodes looked at, assuming that a client which asks for the first answer causes no further work. It is a model and not a measurement of compiled code. Looking a key up in the decisions isn't counted.

| Tree | Fuel to finish | Widest layer | Nodes to the first answer, by layers | Depth first | Nodes in all, either way |
| --- | ---: | ---: | ---: | ---: | ---: |
| CA10F's triangle, n = 2 | 3 | 4 | 5 | 4 | 16 |
| n = 4 | 5 | 8 | 5 | 4 | 43 |
| n = 8 | 9 | 16 | 5 | 4 | 133 |
| Complete, height 3 | 3 | 8 | 8 | 4 | 15 |
| Complete, height 5 | 5 | 32 | 32 | 6 | 63 |
| `swamp`: a failing part of 31 nodes left of a success | 5 | 16 | 3 | 33 | 33 |

- **The whole result** needs the same nodes in both orders, for every tree and fuel (`same-work`).
- **The first answer** can come sooner or later. All cheaper nodes come first here, and everything to the left comes first there.
- **The width** at most doubles from layer to layer (`doubles`). On the triangle it was 2n for the sizes counted. The depth-first search holds only the open right sides of one path.

## 6. Comparison with an independent account

`agda/ca12a/layers.py` lists the paths of a tree, gives each its price, and sorts them. It knows no layers. Agda has to compute the same by `refl`.

| Compared | Extent |
| --- | --- |
| Ordered answers, status, every waiting subtree with its decisions, going on, width and work, at every fuel up to one more than needed | 60 random trees from a fixed seed: 1,940 equations |
| Ordered answers, status, width and work | The generated triangle for seven sizes up to 8, and complete trees up to height 5: 289 equations |

In 25 of the 60 trees the order differs from the depth-first one. The random trees include each of the cases of section 4. Four wrong accounts were tried and Agda refused each: ties from the right, both sides with the left decision, a repeated key paid twice, and exhausted once every success is there.

The random trees and their prices come from CA11E's landed script.

## 7. Trust and limits

All six modules are **verified core** ([Architecture](../ARCHITECTURE.md#agda-audit-classes-and-strictness)). There is no executable support, and none reaches `Agda.Builtin.Strict`. Each was checked as a root from no interface files, in a copy without the Cubical library.

| Root | Our modules reached | Builtin modules |
| --- | --- | --- |
| `Layers` | 4 | 8 |
| `Work` | 5 | 8 |
| `Account` | 10 | 8 |
| `Order` | 11 | 8 |
| `Ranked`, `Controls` | 12 | 8 |

Each has exactly the options `--safe --cubical-compatible`, with warnings as errors. There is no postulate and no new assumption. What is trusted is Agda's checker with these builtins. The two modules of equations that the script writes into its copy are tests outside both classes.

- **Finite trees only.** The price counts open choices and isn't time.
- **Demand isn't proved.** The program is written so that a first answer needs nothing after it. No compiled probe confirms that here.
- **The decisions are the plain list.** Another store would need its own agreement proof.
- **The waiting layer can be kept for later**, but holds its subtrees and decisions in memory all that time.

## 8. Reproducing this

- The replay: `nix-shell agda/toolchain.nix --run 'python3 agda/ca12a/layers.py'`, about a minute. CI doesn't run it.
- The audit of the roots: `agda/caf2/run.sh roots` with `clients/CA12A/` and each of `Layers.agda`, `Account.agda`, `Order.agda`, `Ranked.agda`, `Work.agda`, `Controls.agda`.
- The whole pilot check: `agda/scripts/check.sh`.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. The tested revision and its CI run are named in the pull request.

## 9. Recommendation

1. **Keep depth first as the reference and default.** Offer this order only to a client that asks for cheap answers first or raises its budget step by step.
2. **Before such a client exists, don't move it into shared code.** If one appears, first measure compiled time to the first answer and live memory on wide trees.
3. **Next comparison:** check this step's waiting subtrees against CA12B's terminal paths, once both have landed. A waiting subtree whose terminal paths all fail explains a cut that hides no answer.

No decision of Tim's is needed for this step to land.
