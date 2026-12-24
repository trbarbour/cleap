# Report: step CA12C (what a sequence costs when its parts share decisions)

24 December 2026 · Claude for Timothy Barbour · Brief [CA12C](../TASK-AGDA-AFTER-488.md#ca12c) · Trace [`doc/trace/CA12C.md`](../trace/CA12C.md) · Base `358a91a1` · Sources [`agda/clients/CA12C/`](../../agda/clients/CA12C), [`agda/test/refused/CA12C/`](../../agda/test/refused/CA12C)

## 1. Answer

**If the first part hands its decisions on, the prices add.** The price of a derivation of `t >>= k` is the price of its first part plus the price of its second part, read from the state in which the first part ended.

**If the second part begins again from the common start, it also pays for every key that both parts decide.** So the two prices together exceed the price of the sequence by exactly the number of shared keys:

    price of the sequence + number of shared keys = price of part 1 + price of part 2

The number of shared keys needs only the two parts and not the sequence. Both equations hold for every finite tree, every continuation and any starting decisions, including a start that holds a key twice. No support invariant is missing, so the restricted case that the brief allowed wasn't needed.

**The price is the size of a set**: the keys that are open at the start and decided at the end. Hence it depends only on those two states, whatever the tree, the value or the order of the choices.

Everything is in the compatible core. CA9C, CA10G and CA11E are used as they are.

## 2. The support of a derivation

`support δ t d` in `Support` lists the keys that the derivation `d` decides anew, in the order in which it meets them. `δ` is the start.

| Statement | Name |
| --- | --- |
| The price is the length of this list | `price-size` |
| No key is in it twice | `support-once` |
| Each of its keys was open at the start, and is decided at the end | `support-new`, `support-decided` |
| Every key with these two properties is in it | `new-support` |
| Each is the identity of a choice in the tree | `support-occurs` |
| Two derivations with one start and equal final lookups have one price, even in different trees | `price-of-states` |

The start's own keys are thus excluded by a theorem, and not only by the definition.

## 3. The equations

In `Compose`, `p` is a derivation of `t >>= k` from `δ`. CA10G's maps give its parts: `a` and `d` for the first, `q` for the second part threaded, and `e` for the second part restarted from `δ`.

| Statement | Name | Hypotheses |
| --- | --- | --- |
| support p = support d followed by support q | `then-support` | none |
| price p = price d + price q | `then-price` | none |
| support from `θ` = those keys of the support from `δ` that `θ` leaves open, in the same order | `restart-support` | `θ` keeps every lookup that `δ` decides (`Into δ θ`) |
| price from `θ` + number of keys of the support from `δ` that `θ` had decided = price from `δ` | `restart-price` | the same |
| price p + size of `repeats` = price d + price e | `sequence-price` | none |
| The same, starting from any two parts that are compatible | `pair-price` | CA9C's `Compatible`, inside `Dependent` |
| A key is in support p exactly when it is in support d or in support e | `union-in`, `in-union` | none |
| price p = price d + price e | `apart-price` | no identity occurs in both trees |
| price d ≤ price p ≤ price d + price e | `price-bounds` | none |

`repeats` is the list of keys of the first support that are also in the second. By `shared-size-comm` it has the same size if taken the other way round.

`Into δ θ` isn't an extra premise. CA10G's restart needs it already, and the final state of the first part always satisfies it (`final-keeps`).

**For the search**, CA11E turns this into a statement about fuel. The occurrence is returned at fuel `f` exactly when price d + price e ≤ `f` + size of `repeats` (`returned→parts`, `parts→returned`).

**A minimal example.** Draw one coin `i`, then draw the same coin again. The parts cost 1 and 1, they share `i`, and the sequence costs 1. In `Controls` this is `one-shared`, by `refl`.

## 4. The cases

Prices and keys are written by hand, and Agda has to compute the same.

| Case | Sequence | Parts | Shared keys | Name |
| --- | --- | --- | --- | --- |
| Disjoint draws | 2 | 1, 1 | none | `disjoint` |
| One shared key | 1 | 1, 1 | `i` | `one-shared` |
| Two shared of three, in another order, one met three times | 3 | 2, 3 | `i`, `j` | `two-shared`, `in-order` |
| Conflicting decisions | no occurrence | 1, 1 | not defined | `each-alone`, `conflict`, `no-occurrence` |
| A start that holds `i` twice, with opposite bits | 1 | 0, 1 | none | `from-shadowed`, equal to `from-plain` |
| The same start, both parts draw `j` | 1 | 1, 1 | `j` | `again-shadowed` |
| Constant continuation, first result 0 | 1 | 1, 0 | none | `two-prices` |
| Constant continuation, first result 1 | 2 | 2, 0 | none | `two-prices` |
| Constant continuation that draws `j`, after result 1 | 2 | 2, 1 | `j` | `drawn` |

Three of these rule out a simpler statement:

- **Prices don't just add.** `one-shared` refutes it (`not-just-added`).
- **The keys don't say whether two parts fit.** In the conflicting case the keys are those of the shared case, and there is no occurrence at all. `keys-dont-decide` refutes the general claim. The union formula therefore holds for compatible parts only, and compatibility compares the bits.
- **The price doesn't belong to the final value.** A constant continuation erases the first result, and both occurrences then give 5, at prices 1 and 2 (`no-price-of-result`). CA10G's first component keeps them apart.

`six-entries` gives a further warning. CA9C's `merge` keeps all entries of both lists: here six entries for two keys, of which one is new. The length of a merged state isn't a count of keys.

Four refused files each have an accepted twin before the refused line: `PaidTwice`, `ConflictingParts`, `StartIsPaid`, `FinishedByPrice`.

## 5. Why the price of one occurrence can't certify exhaustion

The support contains only the keys on the path of that occurrence. A branch that the path didn't take can hold further open choices, and nothing in the price mentions them. `Controls` shows this in two steps:

- `not-finished`: a search given exactly the price of an occurrence returns it, and can still be cut. In `erased` the other occurrence is still missing.
- `finish-apart`: this doesn't depend on a missing answer. The trees `only-one` and `lonely` both have one occurrence, with the same label and the price 1 (`same-price`). `only` proves that `lonely` has no other. The first is finished at fuel 1, and the second needs 2, because its other branch has one more choice before it fails.

So no function of the label, the value and the price can say at which fuel the search is finished. That takes `need` of CA10E, which looks at all branches of the tree.

## 6. Trust and limits

| Root | Class | Our modules reached | Builtin modules |
| --- | --- | --- | --- |
| `Support` | verified core | 15, itself included | 8 |
| `Compose` | verified core | 20, itself included | 8 |
| `Controls` | verified core | 21, itself included | 8 |

- `agda/caf2/run.sh roots` gave its verdict, compatible core, for the three roots together. Every module of ours that they reach has exactly the options `--safe --cubical-compatible`, under a library file with `--safe -W error`. There is no postulate. None reaches `Agda.Builtin.Strict`. The step has no executable support.
- **Machine-checked:** all statements named in sections 1 to 5, except where the text says otherwise. **By argument:** the last paragraph of section 5, from the two trees before it. **Observed or assumed:** nothing beyond Agda's checker with these builtins.
- **Finite trees only**, and one price: open choices on a path. It isn't a measure of time, and nothing was compiled or timed.
- **Two parts.** A longer sequence follows by applying the equation again. The shared keys are then counted at each step against the union so far. A closed formula for n parts wasn't written.
- **The value `a` stays in the statement.** The second tree depends on it, so the pair can't be read as two independent searches unless the continuation is constant.

## 7. Reproducing this

- The three modules and four refusals: `agda/scripts/check.sh modules studies1 studies2`. The groups are discovered by their directory names. The whole pilot check is `agda/scripts/check.sh`.
- The audit: `agda/caf2/run.sh roots clients/CA12C/Support.agda clients/CA12C/Compose.agda clients/CA12C/Controls.agda`.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. The tested revision and its CI run are named in the pull request.

## 8. Recommendation

1. **State costs of sequences with `then-price`.** It needs no count of shared keys, and a scheduler that threads its decisions has both numbers at hand.
2. **Use `sequence-price` where parts are searched apart and joined**, for instance when the results of `k a` are kept from the common start. The fuel for the joined occurrence is then known from the two parts, without a new search.
3. **Keep `need` for completion**, as section 5 shows.
4. **Move `support` into shared code only on a second use.** It is the natural candidate, since `price` is its size.

The next decision is whether a later step should search the parts apart. This step gives its fuel accounting and doesn't argue that it would be faster. No decision of Tim's is needed for this step to land.
