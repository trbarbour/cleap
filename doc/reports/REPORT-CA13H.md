# Report: step CA13H (finite unknowns that keep their correlations)

24 December 2026 · Claude for Timothy Barbour · Brief [CA13H](../TASK-AGDA-PARALLEL-502.md#ca13h) · Trace [`doc/trace/CA13H.md`](../trace/CA13H.md) · Base `fc304421` · Sources [`agda/clients/CA13H/`](../../agda/clients/CA13H), [`agda/test/refused/CA13H/`](../../agda/test/refused/CA13H)

## 1. Answer

**Yes, for a conjunction of bindings, equalities and disequalities between Boolean unknowns.** A store with one entry for each unknown keeps every correlation that such constraints can make. No valuation is listed until a client asks for the list.

- **An update is exactly an intersection.** The new store has the models of the old one that satisfy the constraint.
- **Every contradiction in the fragment is found**, at the constraint that causes it. A reported contradiction is always a real one.
- **Read out, the store gives the same list as an independent enumerator** of all valuations: the same members, order and multiplicity.

All this is proved for every number of unknowns and every problem in the fragment. The limit is disjunction: no store of this kind has exactly the models of `x or y` (§5).

**Models aren't derivations.** The store has a set of models, and the runtime's search returns one occurrence for each derivation. §6 shows how the two numbers part, and what would be needed to count derivations.

## 2. The language and the store

`Language` has unknowns in a context of size `n`, and three constraints: `x is b`, `x ≐ y` and `x ≢ y`. A problem is a list of them, all of which must hold. `Sat` and `All` give the meaning by total valuations, before any store is defined.

**In the store each unknown is open or defined by older ones.** The definition is a bit, or an older unknown, possibly negated. The type allows nothing else. This has three consequences:

| Consequence | Name |
| --- | --- |
| A store has no cycles, and always has a model. So a contradiction can't be stored. It is the absence of a store | `model`, `model-in` |
| The newest unknowns can be hidden by dropping their entries | `hide` |
| An update is a recursion on the context, with no search and no fuel | `meet` |

An equation between two forms is added at the newest unknown. If that unknown is defined, its definition is put in its place. If it is open and occurs on one side, it gets defined. Otherwise the equation goes to the older ones.

## 3. The theorems

| Statement | Name |
| --- | --- |
| After a successful update, a valuation is in the new store exactly when it is in the old one and satisfies the constraint. After a failed one, there is no such valuation | `tell-exact` |
| The same for a whole problem | `solve-exact` |
| If a constraint contradicts the store, the update reports it | `tell-finds` |
| `solve` reports a contradiction exactly when the problem has no solution | `contradiction` |
| The store read out is the enumerator's list. Without a store, that list is empty | `same-list` |
| The number of models is a product of one factor 2 for each open unknown | `models`, `listed-count` |

The enumerator is `brute` in `Brute`. This module imports the language and not the store.

**Queries after projection**

| Statement | Name |
| --- | --- |
| `can` says whether some unknowns together can have given bits. It is `true` exactly when some solution of the problem shows these bits, whatever the others are | `can-exact`, `projected` |
| After `hide`, the store has exactly the projections of its former models | `hide-exact` |

**Three kinds of not knowing**

| Result | What it says | Name |
| --- | --- | --- |
| `unresolved` | There is a model with each bit | `ask-means` |
| `known b` | All models have the bit `b` | `ask-means` |
| `contradictory`, or no store | There is no model | `run-says`, `solve-exact` |
| `stopped` | The budget is spent. The store so far and the constraints still owed together have the models of the problem. Whether there are any isn't said | `run-says` |

The budget is a number of constraints. A contradiction is a proof at any budget. A stop isn't.

## 4. The cases

All are in `Controls`, by `refl` against results written by hand.

| Case | Result | Name |
| --- | --- | --- |
| An alias written either way, with either unknown bound, before or after | The bit reaches the other one | `forwards`, `backwards`, `bound-first`, `by-difference` |
| `x ≐ y`, `y ≐ z`, `x ≢ z` | Contradiction. Any two of the three have two solutions | `chain-found`, `chain-minimal` |
| Three unknowns, all different | Contradiction, since there are two bits | `all-different` |
| A constraint that follows from the others | The store stays the same, also as a term | `redundant` |
| `x ≐ y` against `x ≢ y` | All four single unknowns are open. The joint answers have nothing in common | `each-open`, `joint` |
| Sixteen unknowns in a chain of aliases | Two models. The two ends can't differ | `two-models`, `ends-tied` |
| Two problems that stop at budget 2 with the same store | At 3 one is solved, and the other contradictory | `stops`, `goes-on` |

**The minimal example is the fifth.** `equal` and `different` have the same answer for each unknown alone, and `can` for `x` and `y` both true is `true` for one and `false` for the other. `marginals-dont-decide` states it in general: no table of single unknowns can answer joint queries.

Four refused files each have an accepted twin before the refused line: `LostCorrelation`, `StoppedIsNoContradiction`, `YoungerDefinition`, `ModelsAreNoOccurrences`.

Two faults were put into `meet` on a copy: one dropped a negation, and one accepted `true = false`. Agda refused `meet-top-exact` or `meet-exact` for each.

## 5. The limit of the fragment

`x or y` has three of the four valuations as models. `no-store-for-or` proves that no store has exactly these. So a disjunction needs another kind of store, or a choice that splits the store in two. A finite domain with three or more values is outside too: there `x ≢ y` no longer determines `x` from `y`, and disequalities can form a colouring problem.

## 6. Sets of models and lists of occurrences

`Occurrences` runs small trees through `Kics.Runtime`'s search.

| Tree | Occurrences | Models | Name |
| --- | --- | --- | --- |
| `x ≐ y`, by one key read twice, or by a guard over two keys | 2 | 2, the same list | `agreeing` |
| Draws `x` and `y`, shows `x` | 4 | 2 after hiding `y` | `found-twice`, `hidden-once` |
| Draws `x` only | 2 | 4 in the context of `x` and `y` | `unread` |
| The same tree on both sides of a choice | 4 | 2 | `said-twice` |
| Branches exchanged | the other order | no order | `other-order` |

So the number can differ in both directions. `values-dont-count` proves that trees with the same set of values can have different numbers of derivations, by the second and third tree. `nothing-there` and `nothing-yet` keep an exhausted search without answers apart from a cut one.

**What evidence would be needed to count derivations.** This is an argument from these cases and not a theorem. One needs a bijection between the derivations and the models of a store, which calls for:

1. **A key for each unknown**, the same wherever the unknown is used, and different keys for different unknowns.
2. **The keys that each path reads.** A path that leaves `u` open unknowns unread stands for 2ᵘ models. Either every path reads all, or the models are grouped by the read ones.
3. **Hidden unknowns kept in the count.** Hiding is a projection of sets, and forgets how many models had the same visible part.
4. **A label for each source of repetition that isn't an unknown**, such as two branches that say the same.

Given these, `models` could give the number. Without them it is the number of solutions and nothing more.

## 7. Trust and limits

| Root | Class | Our modules reached, itself included |
| --- | --- | --- |
| `Language` | verified core | 2 |
| `Brute` | verified core | 4 |
| `Store` | verified core | 4 |
| `Enumerate` | verified core | 6 |
| `Query` | verified core | 5 |
| `Controls` | verified core | 8 |
| `Occurrences` | verified core | 10 |

- `agda/caf2/run.sh roots` gave its verdict, compatible core, for the seven together. Each reaches the same eight builtin modules, which the trace lists. None reaches `Agda.Builtin.Strict`. There is no postulate and no executable support.
- **Machine-checked:** everything in §3 and §4, `no-store-for-or`, and the table in §6. **By argument:** the remark on larger domains in §5 and the list in §6. **Measured:** nothing.
- **Not linked to the runtime.** The language is private. No tree is translated into a store, and the narrowing relation isn't mentioned. The trees in §6 are examples.
- **No claim about speed.** A definition is followed one step for each older unknown, so an update costs at most a number of steps proportional to the context. This was read off the definition and not measured. `can` repeats this for each bit it is asked about.
- **Booleans only**, a fixed finite context, and unknowns ordered by age. A constraint between an old unknown and a new one always defines the new one. For two bits, the equation can always be solved that way.

## 8. Reproducing this

- Modules and refusals: `agda/scripts/check.sh modules studies1 studies2`, or the whole check without arguments.
- The audit: `agda/caf2/run.sh roots` with `clients/CA13H/` before each of `Language.agda`, `Brute.agda`, `Store.agda`, `Enumerate.agda`, `Query.agda`, `Controls.agda` and `Occurrences.agda`.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. The tested revision and its CI run are named in the pull request.

## 9. Recommendation

1. **Keep the ordering by age as the design of a delayed store.** It makes contradictions unstorable and hiding exact, and both come from the type.
2. **Let a client ask `can` about several unknowns together**, and never combine answers about single ones.
3. **Don't replace the search by this store.** It answers which values are possible. The runtime's contract counts derivations.
4. **The next decision, if the line is continued:** whether to translate the smallest useful class of trees, those that draw some keys and compare them, and to prove the bijection of §6 for it. That would show whether item 2 of the list can be met without following each path.

No decision of Tim's is needed for this step to land.
