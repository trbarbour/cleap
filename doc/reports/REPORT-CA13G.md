# Report: step CA13G (how much of a lazy list one observation demands)

24 December 2026 · Claude for Timothy Barbour · Brief [CA13G](../TASK-AGDA-PARALLEL-502.md#ca13g) · Trace [CA13G](../trace/CA13G.md) · Base `fc30442` · Sources [`agda/clients/CA13G/`](../../agda/clients/CA13G)

## 1. Answer

**An observation demands one definite part of the list for each of its answers, and it is given by a small table.** A part is a list with holes. Where there is a hole nobody looks, so a failure there does no harm and a choice there isn't made.

| Observation | Answer | Part demanded |
| --- | --- | --- |
| Constructor | empty | `[]` |
| | a cell | a cell with a hole for its head and a hole for its tail |
| First element | none | `[]` |
| | `x` | a cell with the whole number `x`, and a hole for its tail |
| First `n` elements | `x₁ … xₖ`, with k < n | the complete list. The answer shows that it ended |
| | `x₁ … xₙ` | those `n` cells, and a hole for the rest |

The table is in [`Source`](../../agda/clients/CA13G/Source.agda), which imports no tree, no identity of a choice and no search. Checked in Agda, for each of these observations:

- **The table is right for every runtime list** (`meets`, in [`Observe`](../../agda/clients/CA13G/Observe.agda)). The ways in which the observer reaches an answer are, one to one, the ways in which the list yields that part. Both decide the same things in the same order. This holds from any earlier decisions, and also if identities repeat inside the list.
- **No other part would do** (`only-part`).
- **The tree interpreter agrees with the source** (`observed`, in [`Correspond`](../../agda/clients/CA13G/Correspond.agda)). For a source list `e` and an answer `r`, the derivations at run time correspond one to one to `e ⇓ˡ part of r`.
- **The interface suffices for the three observations of the brief.** The first one that it can't express is one that reaches one answer through two different parts. The repair is a sum over the parts, and it leaves the interface as it is (section 6).

Nothing shared was changed. The list is a private type, and no generator makes it.

## 2. The fragment

A source list is `[]`, a cell, a choice of two lists, or a failure. A head is a number with choices and failures of its own. So a choice or a failure can stand in the spine, in a head and in a tail, independently. Lists are finite.

The judgement `e ⇓ˡ p` is defined by recursion on `e` and `p`. A hole is yielded in exactly one way, whatever stands there. Everywhere else, the two sides of a choice add up and a failure has no way. A runtime list has generated numbers as heads, and all its parts are unevaluated values. Each place has a supply of its own.

**A failed list and a cell whose fields both fail are different.** The constructor observation has no answer for the first and one for the second (`told-apart`). The first element fails on both, so it can't tell them apart (`not-told-apart`).

## 3. What is compared, and how

| What | Compared as | Theorem |
| --- | --- | --- |
| Multiplicity | One-to-one correspondence of derivations. Two ways to one answer count twice | `ways≅` |
| Final decisions | The **same list**, in the same order, as `marksˡ` reads off the source derivation | `decided-as` |
| Cost | The price of a derivation (CA11E) is the number of choices in its source derivation | `observed-price` |
| Cut | A search with fuel `f`, cut or not, returns exactly the source derivations that cost at most `f`, each at one position | `within-fuel` |
| Exhausted | All source derivations are returned | `finished` |

A cut doesn't say that an answer is missing. `[] ⁇ (fail ⁇ fail)` with fuel 1 returns its only answer and still reports a cut (`only-failure`, refused `CutAsFinished`). Nothing is stated about the order of the answers in general. The orders in the controls are computed.

## 4. The controls

The expected lists in [`Cases`](../../agda/clients/CA13G/Cases.agda) are written by hand, and Agda's evaluator computes the search.

| List | Constructor | First | First two |
| --- | --- | --- | --- |
| `[]` | empty | none | |
| fails | **no answer** | no answer | |
| `1 ∷ fail` | cell | 1 | **no answer** |
| `fail ∷ 2 ∷ []` | **cell** | | |
| `fail ∷ fail` | **cell** | no answer | |
| `(0 ⁇ 1) ∷ []` | **cell, once** | 0, 1 | |
| `(0 ∷ []) ⁇ (1 ∷ [])` | cell, **twice** | 0, 1 | |
| `0 ∷ ([] ⁇ (1 ∷ []))` | | **0, once** | `0`; `0 1` |

**The fuel differs too.** For `(0 ⁇ 1) ∷ []` the constructor observation is exhausted with fuel 0, and the first element needs 1.

**One selected cell, observed twice.**

- With **one evaluation** (a shared key), the two observations together need the join of their parts (`shared≅`). For any runtime list, from any decisions, that is `One.joined`. If the parts clash, no way leads to both answers (`One.clash`). Here the final decisions agree as lookups only.
- With **an evaluation for each** (fresh keys), every way of the one goes with every way of the other (`fresh≅`), and the decisions are those of the first and then those of the second (`fresh-labels`).

For the first element of `(0 ∷ []) ⁇ (1 ∷ [])` that gives (0,0) and (1,1) when shared, and all four pairs when fresh. If only the constructors are observed, the answers are equal and the count still differs: two and four.

## 5. When an eager traversal agrees

The eager observer reads the whole list first, and then observes the value ([`Eager`](../../agda/clients/CA13G/Eager.agda)).

- **It agrees at each answer whose part is a complete list already** (`eager-agrees`), with the same multiplicity and the same decisions. For a prefix these are the answers that show the end of the list (`prefix-agrees`). So a bound that is longer than the list is a context in which it agrees.
- **It never gives an answer that the observation itself doesn't give** (`eager-within`). The lazy way decides no more than the eager one.
- **It can lose answers, repeat them, and be cut early.** The constructor observation distinguishes the two in each manner: on `1 ∷ fail` the eager one has no answer, on `(0 ⁇ 1) ∷ []` it has two for one, and with fuel 0 it is cut there while the lazy one is exhausted.

## 6. The first observation that doesn't fit

"**Is there a zero among the first two elements?**" The answer yes is reached with `0 ∷ hole` or with `1 ∷ 0 ∷ hole`, among others. `not-one-part` proves that no single part will do for it, so it is no `Observation` ([`Boundary`](../../agda/clients/CA13G/Boundary.agda)).

**What it takes.** Let the observer report the route that it took: the heads it passed, and why it stopped. A route has one part, so the routes are an ordinary `Observation` (`route-of`). Forgetting the route gives a sum:

`Derivation [] (zeroAmong n (listᴸ [] e)) b ≅ Σ r, (e ⇓ˡ part of r) × (verdict r ≡ b)`

`forgetting` is this step for any observation and any function of its answer. The cost is one type of routes and one proof by recursion on the list, about 80 lines here, and a sum in each statement. What a client loses is that an answer alone no longer says how much was demanded.

**A different kind of limit:** "does the tail fail?" can't be answered by any tree, since a failure ends the path that asks. That needs evidence about the whole search, not a better observer. I give no proof of this.

## 7. Alternatives rejected

| Alternative | Why not |
| --- | --- |
| Demand as a number of cells | It can't separate a cell from its head, which is the question |
| `Maybe` a part, for answers that can't occur | The answers of a prefix are lists of at most `n` elements by their type, so every answer has a part |
| States that agree as lookups, as in `Link.Follow` | The stronger comparison costs little here, and the price follows from it |
| A sum of parts in the interface from the start | None of the three observations needs it, and it can be added from outside |

## 8. Limits

- The translation from source lists is written by hand. It allocates as generated programs do, but no generator makes it and `certify` knows nothing of it.
- A source list has no variables, so its places don't share a choice. The theorems about runtime lists do cover shared identities (`tied`).
- Lists are finite. An observer of an infinite list isn't treated.
- The observers read a head to its end or not at all. The parts and `⇓ˡ` allow a number to be demanded partly.
- An observer that skips a head and comes back to it, such as "the last element", isn't treated. It also needs a sum, over the length.
- Nothing was compiled or timed.

## 9. Evidence

| Check | Result |
| --- | --- |
| `agda/scripts/check.sh`, clean checkout of `38e37a8` | Exit 0 in 17 minutes on four cores, with the audit alongside for part of it. All seven parts passed. The eight modules were found and accepted, and the six refusals were refused as expected |
| `agda/caf2/run.sh roots`, all eight modules | Exit 0: all in the compatible core under `--safe -W error`, reaching 12 (`Source`), 22 (`Same`), 37 (`Observe`), 43 (`Correspond`), 44 (`Twice`), 45 (`Eager`), 44 (`Boundary`) and 70 (`Cases`) modules |
| Refusals, each with an accepted twin in the same file | Six: one cell seen as two, the constructor through an eager traversal, a failed spine as a cell, a failed head as first element, the eager law at the bound, a cut as finished |

All eight modules are in the checked core. There is no executable support, and `Agda.Builtin.Strict` isn't reached. There are no postulates and no holes.

**Replay**, from the repository's root:

```
nix-shell --pure agda/toolchain.nix --run 'cd agda && agda clients/CA13G/Cases.agda'
agda/caf2/run.sh roots clients/CA13G/{Source,Same,Observe,Correspond,Twice,Eager,Boundary,Cases}.agda
agda/scripts/check.sh
```

The smallest witness is `Cases.Eagerly.lost-tail` beside the constructor's answer for `failedTail`.

**Checked, observed, assumed.** Every statement above that names a definition is checked by Agda. The tables of section 4 are computed by its evaluator. That a generated list type would satisfy the same theorems is my judgement.

## 10. The decision

**I recommend no new shared interface yet.** For a client that needs lists, take the table of parts as the specification and give each observation its `needs` and `meets`. Use a constructor observer wherever only the constructor is asked for, and never replace it by a traversal. Generated list types are a separate decision. If they are wanted, `demandᴸ` is what the generator would have to make beside the observer, as it already does for numbers and pairs.
