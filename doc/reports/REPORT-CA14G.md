# Report: step CA14G (depth-first search with a limit that is raised)

25 December 2026 · Claude for Timothy Barbour · Asked for by Tim on 25 December (a hybrid such as iterative deepening: demand some results, then more) · Trace [`doc/trace/CA14G.md`](../trace/CA14G.md) · Base `8165e17` · Sources [`agda/clients/CA14G/`](../../agda/clients/CA14G), [`agda/test/refused/CA14G/`](../../agda/test/refused/CA14G), [`agda/ca14g/`](../../agda/ca14g)

## 1. Answer

**A hybrid is worth offering by name, but not as the default.** It finds a cheap answer beside a huge tree that only fails: 6 ms in a case where depth-first search has no answer after 20 s. Where all answers are deep it fails in the same way: depth-first search needs 5 ms, and the hybrid has no answer after 20 s.

**Keep the subtrees that wait, and raise the limit in steps of one.** That repeats no work, on any tree. Restarting from the root returns exactly the same answers in the same rounds, and pays for a whole search each time.

**Restarting has one advantage, memory, and only if the tree is computed again in each round.** At price 18 it held 0.04 MB, against 64 MB for keeping. If the root is held between rounds, the explored tree stays in memory and the advantage is mostly lost (49 MB).

**A lazy join alone doesn't do this.** Demand decides when a search stops. It doesn't change where the search looks first. For that the search needs a limit.

## 2. The two searches

The price of an answer is the number of open choices on its path, as in CA11E. A round searches depth first up to a limit on the price. The next round has a higher limit.

- **`Keep`** is CA11F's pausing machine with one change. An open choice at the limit is kept with its decisions, instead of only setting `cut`. Raising the limit opens both its sides.
- **`Again`** goes back to the root. It is silent up to the old limit, so it returns only new answers.

Both can pause after any transition. `Keep.ask` goes on through as many rounds as it takes, until it has k more answers, nothing is left, or a quota is spent.

**How this relates to what exists.** With a first limit of 0 and steps of one, the order is CA12A's, cheapest first. With a first limit that is high enough there is one round, and the order is depth-first. So the first limit is the real setting of the hybrid.

## 3. What is proved

For every finite tree, any earlier decisions, and any list of limits:

| Statement | Name |
| --- | --- |
| Both searches return the same answers in the same order in every round, with the status of `Kics.Runtime.search` at that limit | `same-rounds`, `keeping-is`, `repeating-is` |
| A client may change from keeping to restarting between any two rounds, and gets the same rounds | `changing` |
| A round returns exactly the derivations whose price is above the old limit and within the new one, each once | `band-prices` |
| The rounds so far have together the same occurrences as one search at the last limit | `together` |
| However a client asks, each derivation is behind one answer given, one held, or one subtree left, and no other | `accounted` |
| When nothing is left, the client has every answer once | `complete` |
| `ask` returns k more answers exactly, or the state to which its whole quota leads | `ask-is` |
| For any price there is a limit m at least as high, such that everything up to m has been found after the transitions of one search at m, and one for each new round | `in-reach` |
| Keeping: all rounds together take the transitions of one search at the last limit | `keeping-costs` |
| Restarting: a round takes those of a whole search at its limit, and all rounds at most as many such searches as there are rounds | `Repeated.advance-work`, `repeating-costs` |
| At limit n at most 2ⁿ choices wait. A complete tree has that many | `waiting≤power`, `full-waits` |

`in-reach` is what depth-first search can't offer. Its first answer also waits for everything to the left, however deep.

## 4. Measurements

Medians of seven rounds, elapsed ms, with ranges in `recorded/measured.txt`. Times include a few ms to start the program. "Doubling" means limits 1, 2, 4, 8 and so on.

| Request | Depth first | Keeping | Restart, tree held | Restart, tree computed again |
| --- | ---: | ---: | ---: | ---: |
| Answer of price 12 beside failing trees of 2⁴⁰ leaves, steps of one | | 8.5 | 11.4 | 11.6 |
| The same, doubling | | 97 | 86 | 57 |
| Answer of price 16, steps of one | | 141 | 148 | 94 |
| Chain of 200 choices, steps of one | 13 | 13 | 446 | 387 |
| The same, doubling | 13 | 12 | 15 | 17 |
| First of 2¹⁴ answers, all of price 14 | 5 | 19 | 20 | 16 |
| Generated triangle, 96, every answer, doubling | 151 | 127 | 155 | 168 |
| Generated triangle, 32, every answer, steps of one | 8 | 7 | 23 | 23 |
| Generated: 8 choices after 100 000 calls, steps of one | 54 | 43 | 172 | 188 |

- **Bushy trees.** Restarting makes twice the transitions there (262,125 against 131,071 at price 16) and still isn't slower. My reading is that the garbage collector copies what the other two hold. I didn't profile it.
- **Chains.** Restarting in steps of one is quadratic in transitions, and 30 times slower here.
- **Doubling** repairs chains and spoils bushy trees. For price 12 it goes on to limit 16, and takes 5 to 11 times as long. So no fixed growth is right for restarting, and keeping doesn't need one.
- **Generated programs.** Keeping costs nothing measurable against depth first: the ranges overlap in all three.

**Without an answer after 20 s or 4 GB:** depth first on the answer of price 3 beside failing trees of 2⁴⁰ leaves (keeping: 6 ms), and both keeping and restarting on 2⁴⁰ answers all of price 40 (depth first: 5 ms).

**Memory**, for the first answer of that price beside the failing trees, steps of one:

| Price | Live MB: keeping | Tree held | Computed again | Resident MiB: keeping | Tree held | Computed again |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 14 | 4.9 | 3.4 | 0.04 | 15 | 14 | 12 |
| 16 | 20 | 14 | 0.04 | 42 | 35 | 12 |
| 18 | 64 | 49 | 0.04 | 177 | 92 | 12 |

Live data are sampled at collections, less often at 18 than at 14 and 16, so each figure is a lower bound.

On the generated triangle of 96 keeping has at most 191 subtrees pending or waiting, and depth first 3. Both hold less than 1 MB.

## 5. Which one for which client

| If | Then |
| --- | --- |
| The whole result is wanted | Depth first, as now. A limit gains nothing |
| All answers are deep, and none is cheap | Depth first with demand (the waiting join, or CA11F's machine) |
| A cheap answer may sit to the right of a very large tree | Keeping, steps of one |
| The same, and too much waits | Change to restarting between two rounds, and have the tree computed again |

Nobody can tell from outside which kind of tree a query has. That is the reason to choose by name and not to change the default.

## 6. Controls

**Closed cases by `refl`:** a dear answer left of a cheap one, equal values in two rounds, a key that is met again in a later round, a tree without answers, a round after the end, a limit raised too early, requests for one answer at a time, and a quota spent before the first answer.

**Three wrong searches** in `Controls`: what waits loses its last decision (it makes up answers 1 and 2), restarting without the silence (7 comes twice), and an open choice that isn't paid for (an answer comes a round early).

**Four refused files**, each with an accepted twin: `SameList`, `OldAnswer`, `StillWaiting`, `OtherLimit`.

**The compiled program** agreed on 10,606 requests with an account that makes no search: it sorts answers into rounds by CA10F's inequalities. Transitions and subtrees held come from a recursive walk that has no frontier. Two faults put into the compiled machines were noticed (`recorded/fault.txt`).

## 7. Trust and limits

- **Verified core:** `Machine`, `Bands`, `Rounds`, `Counts`, `Demand`, `Workloads`, `Controls`, by `agda/caf2/run.sh roots`. `CA14G.Program` is **executable support** and reaches `Agda.Builtin.Strict`. `agda/ca14g/Main.agda` is the driver, with the only postulate, for input and output.
- **Not proved:** time, memory, and that `ask` in the compiled program demands nothing beyond its answers. The measured loop uses the same machines through `resume` and not through `ask`.
- **One transition isn't bounded in time.** Raising the limit goes through everything that waits. A client that must respond quickly would need to do that piecemeal.
- **Finite trees only.** Agda's trees are finite, so "never" isn't a statement here. The trees with 2⁴⁰ leaves stand in for it.
- **The list of decisions** is the runtime's. CA13B's finding applies here too: with compressed decisions, many waiting items could cost much more memory. I didn't try it.
- **The trees that decide the comparison are written by hand.** None of the generated programs has a cheap answer beside a huge failing part.
- One host, one build, GHC's default settings.

## 8. Recommendation

1. **Leave the default as it is.** The strict join stays, and the waiting join is chosen by name.
2. **Offer `Keep` with steps of one as a third named search**, for clients that want some answers and then more. Its first limit is the setting: 0 gives cheapest first, and a high one gives depth first. **Tim decided for this on 25 December.** The shared change is a separate pull request after this one.
3. **Don't offer restarting as a search of its own.** Its use is to bound memory. `changing` proves that a client can let go of all that waits and go on by restarting.
4. **If a client needs that bound,** the next step is a search that changes over by itself when more than a given number of choices wait. This study proves that it is safe, and hasn't built or measured it.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca14g/run.py check'`, and `measure 7 raw.csv`, `memory`, `stopped`, `fault`. Each takes one to three minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca14g/roots.txt)`.
- The audit gate's inventory of these files: `agda/caf3/inventory/CA14G.tsv` (`python3 agda/caf3/gate.py inventory` finds nothing against them).
- The study's whole check: `agda/scripts/check.sh` (passed on base `8165e17`; CI runs it on the current main).
