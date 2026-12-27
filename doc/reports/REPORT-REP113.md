# Report: step REP113 (a second field that needs two choices or more)

27 December 2026 · Claude for Timothy Barbour · Brief REP113 of the work packages after #1033 (`TASK-LEAN-AFTER-1033.md`, #1147) · Base `b19ded70933e805712f383c5b68402905aaaf960` (`main` with #1143) · Lean 4.36.0 · New modules `Cleap/Bridge/REP113Ends.lean`, `REP113Kinds.lean`, `REP113Three.lean`, `REP113Programs.lean` · Tests `Cleap/Tests/REP113Two.lean` · Trace [REP113](../trace/REP113.md)

## 1. Answer

**I found no counterexample, and proved new sufficient conditions. They settle `bend`, the smallest environment that step [REP103](REPORT-REP103.md) left open.** The nine tests decide every client, wherever the pieces toss, if the environment is of one of these kinds:

| Kind | Condition | Status |
| --- | --- | --- |
| `Three₂` | `x₂` has at most three runs from the start | proved |
| `Twice₂` | each value of `x₂` is shown by at most two of its runs | proved |
| `Firm₂` | `x₂` can show both values, and shows them in the same tree if `x₁` is read first | proved |
| `Even₂` | step REP103's second condition | proved there |
| none of these | section 4 | **open** |

No condition is about the pieces, and the kernel computes each one from the environment. `kinds_decide` puts them together. The number of choices in `x₂` isn't bounded for the last three kinds. The brief asked for two choices along the longest path, so for three or four runs. That is settled but for two cases with four runs (section 4).

**Axioms:** `propext` and `Quot.sound` at most, pinned.

## 2. Why

As in step REP103, suppose that the piece `R` ends at the start where `R'` goes on with a tree of ends `D`. Step REP103 asked that *every* tree that looks like the start has as many ends as `x₂` has runs, for each value. For `bend` that is false. This step asks it only of trees that the two pieces really have (`Cut`, `nine_ends`).

1. **Each value at most twice** (`wide_twice`). Too few ends would mean one end in place of two runs. That end would have to leave as many ways to read `x₁` as the two together, and none does.
2. **Both values, in one order** (`enough_firm`). `R'` is in the middle of `x₂` or behind it. A part of `x₂` has fewer changes between its two values than all of `x₂`. But a client sees all changes from the start, by `y12`. So `R'` has just begun with `x₂`, and there are enough ends.
3. **At most three runs, one value** (`enough_three`). Here `D` really can be too small, and I count over the whole trees. For `bend` this is the count. If `R` ends `k` times at the start, `R'` has two ends each time that leave two ways to read `x₁`. Only one run of `x₂` leaves two ways, so `R'` has at least `2k` own runs without `x₁`. With the sizes that `yy` shows, `R'` then has at most as many such runs as `R`. But then it needs at least as many ways to run after `x₂` as `R`, and the places compared one by one show that it has fewer.

The third count is stated for any number of runs (`Rare`, `enough_rare`): narrow trees leave some number of ways often, and the runs of `x₂` leave it rarely.

## 3. Examples and controls

All choices are at place 1, in the environments and in the pieces. So every toss collides, and no labels are kept apart.

* `bend_shared`, `bend_thrice`: two pieces with tosses before, between and after their reads, and an importing client that runs them three times.
* `pairs₄_shared`, `last₄_shared`: one example for each other new kind, which no other kind covers.
* `bend_all`: all 34 orders of tests on the pair of step REP103. Of the nine only `yy` tells it apart. Of the others `y`, `y2`, `y2y` and `yy2` do.
* `bend_client`: a client that tells this pair apart.
* `fork_open`, `swapped_open`: environments of none of the kinds.

## 4. What is left

**The open lemma** (`Rest`; `rest_iff` proves that it is all that is left) is that of step REP103 for environments of none of the four kinds. For four runs of `x₂` these are:

* **One value** (`fork`): four or more runs of `x₂` that all show the same value.
* **One value three times, and another order** (`swapped`): `x₂` shows both values, but in another tree after `x₁`.

**The first obstruction.** With four runs, two of them can leave the same number of ways to read `x₁`. Then `2k` is no longer a bound, since the ends can lie behind either one.

**How much is left, finite.** `scripts/rep113/left.py` takes the 1,161 environments of step REP103. The new kinds settle **917** of them. Of the 244 others, 9 allow ends that are too few.

**The search.** I ran a solver on environments in which both fields always show the same values, for all pairs of pieces up to a number of tosses on each way. **It found no pair that passes the nine tests and differs in `y`.**

| Environments | Number | Tosses on a way |
| --- | --- | --- |
| `bend` | 1 | up to 7 |
| 3 runs of `x₂`, up to 7 ways to read both fields | 214 | up to 5 |
| 4 runs, up to 6 ways | 82 | up to 5 |
| 5 runs, up to 7 ways | 138 | up to 5 |
| 3 to 5 runs, up to 8 ways | 178 | up to 4 |

The counts leave out environments in which ends can't be too few. In all of them `x₁` begins with the choices of `x₂`. The solver isn't part of this change, and its answer is no proof.

## 5. Recommendation

* For two fields the nine tests may take the place of step REP70's ten in all environments of these kinds.
* In the open case keep the ten.
* A next step would be four runs with one value. Where the ends lie behind two different runs, the count has to keep the two apart.
* No change to a procedure, command or default is proposed.

## 6. Limits

* Two fields of one bit, and a piece that gives a bit.
* The roles of `x₁` and `x₂` are fixed by the nine tests, which aren't symmetric.
* **Trust.** As in steps REP18 to REP103: the theorems are about C6's source language and its translation, not about CLeaP's generator (REPORT-C6).

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP113Two
python3 scripts/rep113/left.py             less than a second
```

**Shared files changed:** none. The five modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
