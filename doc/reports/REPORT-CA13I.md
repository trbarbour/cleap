# Report: step CA13I (which decisions a search cache may forget)

24 December 2026 · Claude for Timothy Barbour · Brief [CA13I](../TASK-AGDA-PARALLEL-502.md#ca13i) · Review [during #502](../REVIEW-AGDA-DURING-502.md) · Trace [`doc/trace/CA13I.md`](../trace/CA13I.md) · Baseline `fc304421` · Sources [`agda/clients/CA13I/`](../../agda/clients/CA13I), [`agda/test/refused/CA13I/`](../../agda/test/refused/CA13I), [`agda/ca13i/`](../../agda/ca13i)

## 1. Answer

**A cache for one tree may forget every decision on a key that isn't in the tree.** If two states answer alike on the tree's keys, the search returns the same outcome from both, at the same fuel. That covers the answers in order, their multiplicities and the status. It is proved for every finite tree in the verified core. Nothing is assumed about the two lists of decisions: they can differ in order, length, older entries and other keys.

**The fuel must stay in the cache's key.** The one exception is a result that was exhausted: it also serves every larger fuel.

**A search that goes on after the cached part needs more than its answers.** Each occurrence must come with its value, the decisions that it made itself, and the fuel that it left. The state for the continuation is put together where the result is used. Keeping the whole final state is wrong, and there is a counterexample of two choices.

**Use it only for the outcome of a fixed subtree that is met often and has few keys.** On a ladder of ten shared levels, the cache visits 11 nodes in place of 2047. On a family that reads its keys again, it visits fewer nodes but makes three times the lookups. I recommend no cache in shared code.

All costs here are counts. Nothing was compiled or timed.

## 2. What is proved

| Statement | Name |
| --- | --- |
| `keys t`: every key in the tree, on both sides of each choice | `Keys.keys` |
| Two states agree on a list of keys if each key is decided alike in both, or open in both | `Agree` |
| The same new decision on both sides keeps agreement | `both-extended` |
| **Agreement on `keys t` gives `search n δ t ≡ search n ε t`** | `same-search` |
| With an exhausted result at `n ≤ m`, it also gives `search n δ t ≡ search m ε t` | `reusable` |
| Agreement is the same as equality of the lists of lookups, which a cache can compare | `same-view`, `view-same` |
| A list without repetition serves as well | `covers-choice` |
| `search n δ (t >>=ᵀ k)` is computed from the traces of `t` | `Replay.replayed` |
| **Traces made at `δ` serve at `ε` if the two agree on `keys t`, whatever `k` reads** | `replay-elsewhere` |
| The search with a cache returns what the search without one does, from any well-typed table | `Cache.cached-search` |

**Zero fuel.** A decided key is followed at any fuel, also at zero, so its value matters there too. An open key at zero fuel is cut in both states. With fuel left, both states get the same new decision, and `both-extended` carries the agreement on.

**The estimate can be too large.** With `a` decided to the left in `small`, nobody asks for `b`. Two states that differ on `b` then have equal results, but don't agree on `keys small` (`too-careful`). The cost is a miss that wasn't needed, and never a wrong hit. A smaller set would depend on the state.

## 3. The contract for going on

A `Trace` is a value, the decisions made for this occurrence alone (newest first), and the fuel left. `replay` searches the continuation once for each trace, from the trace's own decisions put before those of the place of use. Agreement is needed on the keys of `t` only, because the continuation reads the current state.

Three weaker contracts fail. In each case `coin` is one choice on `a`, and the continuation is one more choice.

| Kept | Correct | What replay gives |
| --- | --- | --- |
| The whole final state. The old state had `c` left, the new one has it right, and the continuation reads `c`, which `coin` doesn't | `[10, 11]` | `[0, 1]` (`stale`) |
| The values without their decisions, and the continuation reads `a` | `[0, 11]` | `[0, 10, 1, 11]` (`forgotten`) |
| The fuel that was given in place of what was left, with fuel 1 | `[]`, cut | `[0, 10, 1, 11]`, exhausted (`too-much`) |

The cache below keeps outcomes only. Its results may therefore not be used where a continuation follows inside the same search. A cache of traces would need `replay-elsewhere`, and isn't built here.

`replayed` is an equation between outcomes. CA10G's `then≅` already gave the matching correspondence for single derivations.

## 4. The cache

A tree with sharing is a list of definitions, each of which refers only to later ones. **A node's identity is its place in that list**, and `tree` says what it stands for. The table has one cell for each place, and the cell's type names that tree. So an entry can't be put under another node.

An entry has the fuel, the lookups on the node's keys, the outcome, and a proof that the outcome is right for every state with those lookups. An entry with too little in its key can't be given that proof. The table is private to one graph. It is passed on through the search and never shared.

Every request returns its outcome with a proof that `search` gives the same. The checks below are therefore not needed for correctness. They show that hits happen, and when.

| Second request to `shared-coin`, after `a` was decided right with fuel 1 | Result |
| --- | --- |
| `a` right again, with another order, an older opposite decision of `a`, and a decision on a foreign key | Hit |
| `a` not decided | Miss |
| The same state with fuel 0, after an open request with fuel 1 | Miss |

## 5. Costs

Before the first request each node's keys are computed from those of its two parts, without repetition. Every request then looks all of them up, hit or not, and a miss at a choice looks its own key up once more. The last two columns are the search without a cache.

| Family | Key comparisons, once | Keys kept | Hits | Misses | Lookups | Entries met | Nodes, no cache | Lookups, no cache |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `ladder 5` | 30 | 15 | 5 | 6 | 30 | 5 | 63 | 31 |
| `ladder 10` | 210 | 55 | 10 | 11 | 110 | 10 | 2047 | 1023 |
| `revisits 2` | 11 | 7 | 2 | 11 | 27 | 12 | 15 | 11 |
| `revisits 4` | 66 | 26 | 14 | 47 | 237 | 274 | 95 | 79 |
| `revisits 6` | 197 | 57 | 62 | 191 | 1467 | 4682 | 511 | 447 |
| `comb 10` | 165 | 55 | 0 | 21 | 65 | 0 | 21 | 10 |

- **`ladder n`, favourable:** each level is a choice between two uses of the next, on a key of its own. The part below reads nothing that was decided above, so each level is computed once.
- **`revisits n`, unfavourable:** the first `n` levels decide `n` keys, and one shared part then reads them all again. It is met with 2ⁿ different states. The hits come only from its end, where few keys are left.
- **`comb n`:** no part is used twice, so there is nothing to gain.
- **Entries met** counts the entries in the node's cell at each request. At most that many are compared, each by its fuel and the lookups on all the node's keys. A better table could lower this, but not the lookups.
- **Fuel lowers the hits.** In `detour` one part is reached with fuel 2 and twice with fuel 1, which gives one hit and not two.

The comparisons are of whole keys, whose own length isn't counted. The lookups don't count the length of the list of decisions.

## 6. Comparison with an independent account

`agda/ca13i/cache.py` draws 60 graphs from a fixed seed, 57 of them with a shared part. Each gets six requests to one table: different fuels, a shuffled state with a foreign and an older decision, and a state with one relevant decision changed.

- **Results** come from CA11E's landed account, which lists whole paths and knows no cache.
- **Counts** come from a model of the cache in Python, with a dictionary and sets.
- **Traces** and one continuation for each graph are compared with whole paths too.

Agda computes all 180 equations by `refl`. There were 299 hits in 360 requests, counting hits at every node. The same model with the fuel left out of the key gives a wrong result on 20 of the 60 graphs, and with the keys on the right of a choice left out on 2. Agda refused both wrong caches on a small graph, and also a wrong hit count.

Five refused files each have an accepted twin before the refused line: `ChangedBit`, `OmittedKey`, `DroppedFuel`, `StaleState`, `OtherNode`.

## 7. Trust and limits

All four modules are **verified core** ([Architecture](../ARCHITECTURE.md#agda-audit-classes-and-strictness)). There is no executable support, and none reaches `Agda.Builtin.Strict`. Each was checked as a root from no interface files, in a copy without the Cubical library.

| Root | Our modules reached | Builtin modules |
| --- | ---: | ---: |
| `Keys` | 8 | 8 |
| `Replay`, `Cache` | 9 | 8 |
| `Controls` | 11 | 8 |

Each has exactly the options `--safe --cubical-compatible`, with warnings as errors. There is no postulate and no new assumption. The module of equations that the script writes into its copy is a test outside both classes.

- **One fixed tree.** The keys are read off a finite tree that is there. A continuation is a function, so its keys can't be listed this way.
- **The outcome only.** Nothing is said of time, demand or memory. A kept outcome holds all its answers.
- **The search is `Runtime`'s**, with a plain list of decisions. Another store needs its agreement proof first, such as CA10D's.
- **Sharing must be given.** The cache doesn't find equal subtrees by itself, and a graph is written by hand here.
- **Outstanding:** compiled time and live memory.

## 8. Reproducing this

- The replay: `nix-shell agda/toolchain.nix --run 'python3 agda/ca13i/cache.py'`, about a minute. CI doesn't run it.
- The audit of the roots: `agda/caf2/run.sh roots` with `clients/CA13I/` and each of `Keys.agda`, `Replay.agda`, `Cache.agda`, `Controls.agda`.
- The whole pilot check: `agda/scripts/check.sh`.
- The smallest witness: `Controls.used`, two different states and one result. The control beside it: `Controls.another-answer`.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. The tested revision and its CI run are named in the pull request.

## 9. Recommendation

1. **Accept the rule** for the outcome of a fixed tree: the tree's identity, the fuel, and the lookups on its keys.
2. **Add no cache to shared code.** The gain needs parts that are met often and read few keys, and no landed client has been shown to have them.
3. **If a client needs a cached part in the middle of a search,** keep traces and use `replay-elsewhere`. Never keep final states.

No decision of Tim's is needed for this step to land.
