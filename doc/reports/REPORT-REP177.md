# Report: step REP177 (the trees that go on have too many ends)

30 December 2026 · Claude for Timothy Barbour · Brief REP177 of the work packages after #1440 (`TASK-LEAN-AFTER-1440.md`, #1508) · Base: `9af8c3685439b64c221a5cb0a1358998bd9e1d58` (`main` with #1504) · Lean 4.36.0 · Module `Cleap/Bridge/REP177Crowd.lean` · Tests `Cleap/Tests/REP177Seven.lean` · Program `scripts/rep177/` · Trace [REP177](../trace/REP177.md)

## 1. Answer

**A stronger necessary condition, and it settles all 26 environments that step [REP165](REPORT-REP165.md) misses.** So nine tests are enough there, for pieces of any length. No pair of pieces was found that passes nine tests and that the tenth one tells apart.

| What step REP165 misses, with seven runs | Environments | Settled by |
| --- | --- | --- |
| two trees are too much alike | 20 | **one more count** (`alike_many`) |
| the counts allow that only one piece ends at the start | 6 | **the same count with weights** (`single_many`) |

By the program the new condition holds for all 36,036 environments with seven runs. Step REP165's condition is a special case (`Met.many`), so nothing with up to six runs is lost.

**Axioms:** `propext` and `Quot.sound` at most.

## 2. The argument

Two pieces `R` and `R'` pass the nine tests, `R` ends at the start, and `R'` goes on there with a tree `D` that has fewer ends than `x₂` has runs. Take a tree `q` that some runs of `x₂` leave for `x₁`.

Step REP165 asked where an end that leaves `q` lies in the tree of the other piece. If both pieces have one in the same place, it needed the second run, and then a comparison of two trees. That is what fails in the 20 environments.

**The new step asks nothing about places.** The trees that go on are disjoint parts of the tree of one piece. So their ends are ends of this piece (`Places.least`):

> marks of `D` × ends of `R` at the start ≤ ends of `R'` that leave `q`

REP165's `hits_start` gives the right side exactly. It is an inequality, so ends in the same place do no harm. With the older equations for whole pieces there are two conditions. `K` is the number of runs of `x₂`, `κ` of them leave `q`, `D` has `n` ends, and `c` of them leave `q`.

| Who ends at the start | Impossible if | Lean |
| --- | --- | --- |
| both pieces | `κ (K - 1) < (c + κ) (K - n)` | `twin_crowd` |
| only one | `κ (n - 1) < c (K - n)` | `lone_crowd` |

**Weights.** All of this holds if the two sides of each choice have weights and `K`, `κ`, `n` and `c` are sums of weights. In the six environments the second line is an equation with the weight 1, and an inequality with others. The pairs (1, 2), (2, 1) and (2, 2) are enough.

## 3. The condition

`Many` asks for each tree of one piece with too few ends that it is `Packed`, for some `q`. The conditions of the table are `Alone` and `Crowd`. They speak of all such trees that weigh as much as `D` (`Rival`), because another one may go on in another place. `Both` adds step REP132's counts with weights. The parts of step REP165 stay as alternatives. The list of weights is a parameter.

**The second run is still used** in two places: for the same tree on both sides, and in one of three ways to exclude that only one piece ends at the start. `second_run`: only `yy` tells two pieces apart in the first of the 20.

## 4. The settled families

`scripts/rep177/many.py` shares no code with Lean.

| Runs of `x₂` | Environments | Settled by step REP165 | With the new count | With weights |
| --- | --- | --- | --- | --- |
| 3 | 42 | 42 | 42 | 42 |
| 4 | 240 | 240 | 240 | 240 |
| 5 | 1,330 | 1,330 | 1,330 | 1,330 |
| 6 | 7,014 | 7,014 | 7,014 | 7,014 |
| 7 | 36,036 | 36,010 | 36,030 | **36,036** |

* The kernel has a proof of `Many₂` for each of the 26 in the build. For the other 36,010 with seven runs the number is the program's alone.
* Lean's interpreter and the program agree on 186 environments with seven runs: the 26, and 160 drawn at random. Each was asked with three lists of weights, and for 22 of them the condition fails with one of the lists.
* No environment with more runs was counted, as the brief asks.

## 5. What these counts can't do

**There is a tree that no weights exclude** (`ten_balance`). `x₂` has ten runs, and `x₁` waits for two more choices after one of them. For a tree with seven ends both sides of `lone_crowd` are the same polynomial in the two weights (`many.py --balance`). Lean checks this for 36 pairs of weights. This isn't a counterexample: the tree isn't one of one piece, so step REP164's `Held` excludes it, and nine tests are enough.

**When that happens, by hand and not in Lean.** Write `B` for what the start shows. If both sides of `lone_crowd` are equal for every `q` and all weights, then summing over `q` gives

> `(B - n)² = (B - K) (B - 1)`

as polynomials in the weights `x` and `y`. Each factor is a multiple of `x + y - 1`. Divide by it, and write `B̂` for `(B - 1) / (x + y - 1)`, the sum of the weights of all choices. If `B̂` had no repeated factor, it would divide `(B - n) / (x + y - 1)`. This one has no larger coefficient than `B̂` anywhere and no constant term, so it would be 0. Hence **a balanced tree needs an environment where `B̂` has a repeated factor**. In the example it is `(1 + xy)²`.

## 6. First unmet obligation

A proof that `Many` always holds for some list of weights, or an environment where it fails. Two parts are missing:

* a tree that is `Held` and balanced for all weights, or a proof that there is none. If `D` is behind a part `t` of `x₂` with the own tree `N`, then `B` weighs as much as what `t` shows times `N`. That restricts `B̂` further, and I haven't found out how much;
* the same question for two pieces that both end at the start. I have no such analysis for it.

I also searched the ten-run environment for a pair of pieces with step REP132's program, before I saw that it is settled. There is none with up to 7 tosses on a way.

**Recommendation.** Use `Many₂` in place of `Met₂` wherever nine tests are to replace ten. More counting isn't useful. No change to a procedure, command or default is proposed.

## 7. Limits

* Two fields of one bit, and a piece that gives a bit. All runs of `x₂` show one value, and `x₁` always shows the same value too.
* The limits of the environments counted are those of step REP143: two further choices of `x₁` at most after a run, and four in all. The theorem itself has no bound on runs or lengths.
* **Trust.** As in steps REP18 to REP165: the theorems are about C6's source language and its translation, not about CLeaP's generator (REPORT-C6).

## 8. Checks and reproduction

All with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP177Seven             a minute and a quarter
python3 scripts/rep177/many.py                 a quarter of a minute
python3 scripts/rep177/many.py --older         the 26 environments
python3 scripts/rep177/many.py --balance       at once
```

**Shared files changed:** none. The modules are registered as examples by files of their own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
