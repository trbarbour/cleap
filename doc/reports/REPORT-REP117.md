# Report: step REP117 (one theorem from REP109 to REP112)

27 December 2026 · Claude for Timothy Barbour · Brief [REP117](../TASK-LEAN-AFTER-1147.md) · Base `087b1f369ed54d39dcb70968ec6951830119a4de` (#1199) · Lean 4.36.0 · Module `Cleap/Bridge/REP117Final.lean` · Tests `Cleap/Tests/REP117Seven.lean` · Trace [REP117](../trace/REP117.md)

## 1. Answer

**The four steps join, and the review's seven sizes are right.** Take any 1,959 tails that are enough for seven fields, and drop repeated and unknown fields. Then two lists `p` and `q` account for all that is there too much, and all of this holds for these two (`seven`, `Final`):

* no tail is there twice, and the empty tail is there;
* neither `p` nor `q` is a tail, and neither has a field twice;
* with `p` the longer one, the sizes are one of these seven.

| Fields of `p` | Fields of `q` | Common | In neither |
| --- | --- | --- | --- |
| 4 | 4 | 1 | 0 |
| 4 | 4 | 2 | 1 |
| 4 | 4 | 3 | 2 |
| 5 | 4 | 2 | 0 |
| 5 | 4 | 3 | 1 |
| 5 | 5 | 3 | 0 |
| 6 | 4 | 3 | 0 |

**If none of the seven has a table, seven fields need 6,399 orders** (`next_bound`). It is enough to look at the fields `0` to `6`. `next_by_size` has one premise for each size, so later steps can exclude them one by one.

**Whether such tails exist is still open.** The bounds stay at 6,398 and 6,433.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The same two lists throughout

Each of the four steps says "there are two lists", or speaks about given ones. A careless join could take one pair from one step and another pair from the next.

* **`final` is about given lists.** Its premises are the table and *any* two lists that account for its surplus. The conclusion is about these two.
* The lists that REP109 finds are shown to be the given ones, up to order, by REP100's `surplus_unique`. Everything after that is proved for them.
* `Final.unique` and `other_lists`: two `Final` statements about one table are about the same lists. They can only change places if both have one length.

## 3. Which step gives what

| Step | What it takes away or adds |
| --- | --- |
| REP89 | no tail can be left out, so no tail is there twice |
| REP109 | three cases: `q` empty, the same three fields, or both with four fields or more |
| REP111 | `q` isn't empty |
| REP110 | not the same three fields |
| REP112 | at most three common fields |
| counting | the lengths and the seven fields leave seven sizes (`size_cases`) |

`final` needs no premise about repetitions, absence or the empty tail. They all follow from the table's size and the condition of step REP46. `from_types` checks the count the other way: of REP109's 14 types, REP110 and REP112 leave exactly these seven.

## 4. Controls

* **Six fields are too few** (`six`): REP112's table has two absent lists with four common fields. The theorem's conclusion fails for it.
* **No size is void by counting** (`realised`): for each there are two lists of this size. That says nothing about tables.
* `size_cases` is an equivalence, so no size is in the list without need.

## 5. What is left

The first obligation that isn't met is a table, or its exclusion, for any of the seven sizes. REP118 to REP121 prepare that. They can use `Final` as their premise, and `next_by_size` for what an exclusion gives.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP117Seven    # seconds, once REP109 to REP112 are built
```

**Shared files changed:** none. The modules are registered as examples by files of their own. No declaration is generated. No production, CI, command or policy change.
