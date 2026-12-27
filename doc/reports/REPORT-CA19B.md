# Report: step CA19B (a client whose second draw depends on the first)

25 December 2026 · Claude for Timothy Barbour · Brief [CA19B](../TASK-AGDA-CA19.md#ca19b) · Trace [`doc/trace/CA19B.md`](../trace/CA19B.md) · Baseline `c353322` · Sources [`agda/clients/CA19B/`](../../agda/clients/CA19B), [`agda/test/refused/CA19B/`](../../agda/test/refused/CA19B), [`agda/ca19b/`](../../agda/ca19b)

The brief and the review came to `main` after the baseline, so their links work once this step is merged.

## 1. Answer

**The constraint store can stand in for the search when a draw depends on an earlier draw.** It is asked once for each branch, and each branch has a row of its own length. The result is the same outcome as the search's: the same answers, in the same order, with repetitions, and the same status. This is proved in the verified core for all keys, earlier decisions and fuel.

- **The first conditional** draws `x`, stops after `false`, and draws `y` after `true`. Its words are 0, 10 and 11.
- **A second conditional needs no new idea.** The brief asks which induction it would need. It is induction on the program, with the earlier decisions and the fuel left general. The step carries it out, so the theorem holds for any nesting. In fact every finite tree of the runtime has this form (`any-tree`).
- **The status needs an account of its own.** A branch stops if its route fits the earlier decisions and its word costs more than the fuel. Whether its guards could ever hold plays no part. The successful words don't show it.
- **Full rows are a separate request.** A path leaves the keys open that it didn't draw. A caller that wants bits for them asks the store again, with the path's bits as decisions.

## 2. The statement

A **plan** is a block or a split. A block is CA14C's program, unchanged: a fixed word of draws, then guards, then a result. A split draws one bit and goes on with one of two plans, `false` first. `tree` is the search tree of a plan.

`branches` lists the blocks from left to right. Each branch has its **route**, the bits of the splits that lead to it, and the length, keys and guards of its own block. The bits of the route aren't in the row.

For one branch, `observed` does this without a search:

1. It follows the route from the earlier decisions `δ`. If a bit is against a decision, the branch isn't there. Otherwise this gives the number `t` of open keys on the route, and the decisions `ε` at its end.
2. The price is `t + need n ε ks`, with CA18D's `need`. If the fuel is less, the branch gives no answer and a cut.
3. Otherwise CA15A's solver lists the rows for the branch's guards, together with what it must be told of the keys (section 3).

`from-store` joins these results in order. The theorem has no hypothesis:

```
exact-plan : (p : Plan A) (f : Nat) (δ : Decisions) → search f δ (tree p) ≡ from-store f δ p
```

**The same in whole words**, which is how the review tells it (`by-words`). The word of a path is its route and then its row. The answers are the words that are consistent with `δ` and with themselves, whose guards hold, and that cost at most `f`. A word costs one unit for each different key in it that was open at the start. The status is a cut exactly if the list of stopped branches isn't empty.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **The search and the store have the same outcome, for every plan** | `Exact.exact-plan` |
| The same for any tree whose results have a type with at least one value | `as-plan-tree`, `any-tree` |
| **The outcome in whole words, with the stopped branches apart** | `Words.by-words` |
| A word is consistent exactly if its route can be entered and its row is consistent at the end | `consistent-word` |
| The price along the route and then the row is the price of the word | `price-word` |
| The conditions that the solver is told hold of a row exactly if it is consistent | `Told.told-right` |
| So the solver gives CA18D's list for any keys and decisions | `solved-models`, `fixed-word` |
| A path has 2ᵏ completions for a request with k different keys that it left open | `Table.how-many` |
| For the conditional draw, the completions of its paths in order are the table of both keys | `table` |
| Two open, different keys and results that are all 7: fuel 1 gives `7` and a cut, and more gives `7 7 7` | `Controls.early-alone`, `all-three` |

**What the solver is told of the keys.** CA15A's solver sees positions and guards but no keys. The first position of a decided key gets a constant, and each later position with that key a link to the first one. Until 27 December 2026 every two positions with one key got an equality. In the conditional draw this matters if `y` is `x` or was decided before. Without it the solver would offer `0` and `1` for a second draw of `x`, where only `1` is possible (`solver-alone`). CA19A studies this translation for its own sake. Since 27 December its conditions are the ones used here.

**Where the induction needs care.** At a split on an open key with fuel left, both sides go on with one unit less and one more decision, so the statement must hold for all fuels and decisions. With no fuel left the search returns a cut at once. The store's account must then find a branch that stops, and it does because every plan has a branch that can be entered, whatever was decided (`entered-some`). At a split on a decided key, all branches of the other side must vanish, also as stopped ones (`lost`).

## 4. Controls

`a`, `b` and `c` are different keys. Results were written by hand.

| Case | Result | Name |
| --- | --- | --- |
| All results 7, `a` then `b` | Fuel 0: nothing, cut. Fuel 1: `7`, cut. Fuel 2: `7 7 7`, exhausted | `by-fuel`, `by-fuel-store` |
| Its completions | Two, one and one: four for three paths and one visible value | `four` |
| `a` then `a` | Words 0 and 11, and one unit is enough | `one-key` |
| `a` decided `false`, fuel 0 | `7`, exhausted. Nobody asks for `b` | `decided-early` |
| **The late branch always fails** | Fuel 1: `7` and still a cut. Fuel 2: `7`, exhausted | `late-fails-by-fuel` |
| **Every branch fails** | Fuel 1: nothing, and a cut. Fuel 2: nothing, exhausted | `all-fail-by-fuel` |
| A failing branch against a decision | Nothing, exhausted, also at fuel 0 | `not-there` |
| A second conditional | Prices 1, 2 and 3 | `nested-by-fuel`, `nested-prices` |
| A second key chosen by the first bit | Each branch pays for its own key | `other-key-found` |

Three wrong accounts are refuted as general statements:

- **A free bit in the short row** (`not-padded`). It returns the early answer twice, so four answers instead of three.
- **The greatest depth charged in advance** (`not-deepest`). It loses the early answer at fuel 1.
- **The cut read from the words that would succeed** (`not-by-successes`). It calls the search exhausted if the stopped branch fails later. If all results succeed this mistake can't be seen (`unnoticed`).

Six refused files each have an accepted twin before the refused line: `PaddedRow`, `DepthInAdvance`, `HiddenCut`, `SolverWithoutKeys`, `MergedAnswers`, `LateFirst`.

## 5. The review's 729 cases, repeated

`agda/ca19b/words.py` runs every case of the [review](../REVIEW-AGDA-THROUGH-652.md#the-first-conditional-draw): nine pairs of keys, 27 earlier states and three fuels. The review compared two models. Here Agda computes `Kics.Runtime.search` and the store's account, and both must equal the script's list of words by `refl`.

| | Review | Here | Why |
| --- | --- | --- | --- |
| Cases | 729 | 729 | 9 × 27 × 3 |
| An answer beside a cut | 18 | 18 | Both keys open and different, and fuel exactly 1: six ordered pairs, times three states of the third key |
| The early answer, with another open second key | 90 | 90 | The same six pairs and three states, times five: `x` open with fuel 1 or 2, or `x` decided `false` with any of the three fuels |
| Disagreements | 0 | 0 | |

In each of the 90 cases Agda also counts two completions for the early path. That is the doubling a free bit would cause.

**Random plans.** From a fixed seed, 40 plans with up to three splits on a path, blocks of up to two draws, up to two guards and two earlier decisions, at fuels 0 to 4. That makes 600 equations: the search, the store and the number of stopped branches. 35 plans have two or more conditionals on a path. In 4 a cut comes only from branches that fail.

**Wrong accounts.** Seven were refused: the free bit, the greatest depth as everybody's price, stopping only for successful words, stopping against a decision, a second key that is always another one, one charge for all conditionals of a path, and the late branch first.

**Wrong definitions.** On a copy, six changes were each refused by a general proof: the store not told of keys, or of decided keys, a conditional that costs nothing, a forgotten bit of a conditional, a route against a decision, and a price without the route.

## 6. Trust and limits

All six modules are **verified core** ([Architecture](../ARCHITECTURE.md#agda-audit-classes-and-strictness)). There is no executable support. Each was checked as a root from no interface files, in a copy without the Cubical library, with exactly the options `--safe --cubical-compatible` and warnings as errors. There is no postulate and no new assumption.

- **Proofs:** section 3. **Finite checks:** sections 4 and 5. **Measurements:** none, and no claim about speed.
- **One solver call for each branch.** A plan can have exponentially many branches. `any-tree` shows that nothing is left out, and isn't a way to gain anything: there each path is a branch of its own.
- **The store's list isn't cut short.** For an affordable branch all rows are listed. Stopping after some answers isn't covered.
- **`table` is for one conditional without guards.** For more, `how-many` counts the completions of each path, and that all of them together make up the table isn't proved here.
- **Two values for each key**, and no link to generated programs.

## 7. Reproducing this

- The replay: `nix-shell agda/toolchain.nix --run 'python3 agda/ca19b/words.py'`, about a minute. CI doesn't run it.
- The audit of the roots: `agda/caf2/run.sh roots` with `clients/CA19B/` and each of `Told.agda`, `Plan.agda`, `Exact.agda`, `Words.agda`, `Table.agda`, `Controls.agda`.
- The whole check: `CLEAP_AGDA_BASE=c353322ba229bb862f5ac0eda121e833d5f614bd agda/scripts/check.sh`. All eight parts and the audit of the roots passed on this baseline.
- The smallest witnesses: `sevens a b` at fuel 1 for the depth and at fuel 2 for the free bit, `all-fail` at fuel 1 for the hidden cut, and `a` then `a` for the keys.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.

## 8. Recommendation

1. **Give each branch a row of its own length.** An unused bit needs a marker or a rule in every later proof, and without one it changes the number of answers.
2. **Let a solver return the stopped branches beside the answers.** They can be computed from the keys and the earlier decisions, before any solving.
3. **Ask for full rows separately.** Paths and completions are different numbers, and a client should say which one it counts.
4. **Merge branches only where that is proved.** Sharing work between branches, for example a common store for the route, is the natural next question, since the number of branches is the cost of this method.

No decision of Tim's is needed for this step to land.
