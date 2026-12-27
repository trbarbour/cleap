# Report: step REP103 (pieces that toss at a place of the environment)

27 December 2026 · Claude for Timothy Barbour · Brief REP103 of the work packages after #976 (`TASK-LEAN-AFTER-976.md`, #1017) · Base `6e7d9d4fc0d71d3ce9d7f1eb3a45b7058c4d3505` (`main` with #1007, step [REP87](REPORT-REP87.md)) · Lean 4.36.0 · New modules `Cleap/Bridge/REP103Shared.lean`, `REP103Programs.lean` · Tests `Cleap/Tests/REP103Shared.lean` · Trace [REP103](../trace/REP103.md)

## 1. Answer

**For the fragment of the brief, yes: the nine tests decide every client, also if the pieces toss at the place of the environment's choice.** It is enough that `x₂` needs at most one choice from the start. The pieces may toss as often as they like, at any place.

Step REP87 left one case open. There `x₁` settles `x₂`, and a piece has a choice at the place where `x₂` begins. A client sees places and not identities, so a toss of the piece can pass for the beginning of `x₂`.

| Claim | Status |
| --- | --- |
| `x₂` needs at most one choice from the start: the nine tests decide every client, whether it shares the result or runs the piece at each use, also with two different environments | proved (`once_decide`) |
| The same if runs of `x₂` with one value all leave equally many ways to read `x₁` | proved (`even_decide`) |
| Both follow from one condition on the environment, `Wide`, that doesn't mention places | proved (`nine_wide`) |
| The nine tests decide without a condition exactly if the rest holds (section 4) | proved (`left_iff`) |
| That rest | **open**; no counterexample in finite searches |

Neither condition is about the pieces, and the kernel computes both from the environment. **Axioms:** `propext` and `Quot.sound` at most, pinned.

## 2. Why

Compare the trees of the two pieces `R` and `R'` from the start. Suppose `R` ends at the start where `R'` goes on. The tree of ends of `R'` there is `D`. Every end in `D` knows `x₂`.

1. **By `y12`** the ends in `D` together show what the two fields show from the start.
2. **By `yy`** the runs of `R` from the start are as many as those of `R'` after the ends in `D`.
3. **The number of runs after an end** is a sum over what the fields still show, less an amount for each own run that skips `x₁` (`size_ends`). By (1) the sums over `D` and over the runs of `x₂` are the same. So if `D` has, for each value of `x₂`, at least as many ends as `x₂` has runs, then `R'` has at least as many runs after `D` as after `x₂` (`enough`).
4. But `R` has more runs after `x₂` than from the start, since it can end there with `x₂` open. So `R'` has fewer runs after `x₂` than `R` (`fewer_ends`). The rest is as in step REP87: such ends can't be on both sides, and not on one side either.

**Step REP87 got the premise of (3) from the places.** There `R'` had to read `x₂` completely below that point. With a shared place, `D` can lie in the middle of `x₂`. The premise is now the condition `Wide`.

* **One choice** (`wide_once`): `x₂` has two runs, and `D` has at least two ends. Every value that `x₂` can show has to be in `D`, by (1).
* **Equal rests** (`wide_even`): each end of `D` with a value shows at most as much of `x₁` as a run of `x₂` with this value. By (1) the total is the same, so there are enough ends.

## 3. Examples

All choices are at place 1, in the environments and in the pieces.

* `oneWay_shared`: the environment of step REP87's `collision`, with tosses before and after the reads. No earlier theorem covers it.
* `thrice_shared`: an importing client runs these pieces three times and reads both fields in between.
* `twoDraws_shared`: `x₂` waits for two shared draws, so only the second condition holds.
* `collision_now`: the pair of step REP87 that only `yy` tells apart. The environment is covered now, and the tests say *no* as before.

## 4. What is left

**The open lemma** (`Left`) is that of step REP87 with two more conditions: some run of `x₂` makes two choices or more, and two runs with the same value leave different numbers of ways to read `x₁`.

**The first obstruction.** In the environment `bend`, `x₂` reads a coin, and a second one if the first shows 1. `x₁` reads the first coin, and then the second or a third one. Both show nothing. One toss after `x₂` has half of its ends below the first coin 0. These two ends look like the fields from the start, but `x₂` has three runs. So `Wide` fails (`bend_narrow`), and with it the count. The nine tests tell this pair apart all the same, by `yy` (`bend_apart`).

**How much is left, finite.** `scripts/rep103/narrow.py` lists environments with three or four runs of `x₂`, up to three further choices of `x₁`, and all choices at one place. Of the 1,161 that neither condition settles, it finds ends that are too few in **11**. In all 11 `x₂` always shows the same value.

I also ran a solver for all pairs of pieces, with a fixed value for `x₁`: for the 1,161 with up to two tosses of a piece on a way, and for the 11 with up to five. **It found no pair that passes the nine tests and differs in `y` or `2y`.** That program isn't part of this change.

**What a proof would need.** Sums over all ends don't suffice. On paper I took the count for the whole trees, weighted by the depth of each end. Even where the theorem applies, that equation alone has solutions in which the two pieces differ. So the order of the choices has to come in, as it does in step (1).

## 5. Recommendation

* For two fields the nine tests may take the place of step REP70's ten if `x₂` needs at most one choice, or if the second condition holds, also where a place is shared. The conditions of steps REP80 and REP87 stay as further cases.
* In the open case keep the ten.
* No change to a procedure, command or default is proposed.

## 6. Limits

* Two fields of one bit, and a piece that gives a bit.
* The roles of `x₁` and `x₂` are fixed by the nine tests, which aren't symmetric. With the other order one would take the mirrored nine.
* **Trust.** As in steps REP18 to REP87: the theorems are about C6's source language and its translation, not about CLeaP's generator (REPORT-C6).
* `narrow.py` checks the condition for ends that a piece can have. It proves nothing in Lean.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP103Shared
python3 scripts/rep103/narrow.py             less than a second
```

**Shared files changed:** none. The three modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
