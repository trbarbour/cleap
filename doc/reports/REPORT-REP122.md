# Report: step REP122 (four runs or more with one value)

27 December 2026 · Claude for Timothy Barbour · Brief REP122 of the work packages after #1147 (`TASK-LEAN-AFTER-1147.md`, #1203) · Base `087b1f369ed54d39dcb70968ec6951830119a4de` (`main` with #1199) · Lean 4.36.0 · New modules `Cleap/Bridge/REP122Tiles.lean`, `REP122Weigh.lean`, `REP122Runs.lean` · Tests `Cleap/Tests/REP122Small.lean`, `REP122Runs.lean` · Trace [REP122](../trace/REP122.md)

## 1. Answer

**The nine tests decide every client in `fork`, and in all 244 small environments that step [REP113](REPORT-REP113.md) left open.** I found no counterexample. Two new conditions on the environment do it. Neither is about the pieces, neither bounds the number of runs, and the kernel computes both.

| Condition | What it says | Of the 244 |
| --- | --- | --- |
| `Full₂` | However ends after `x₂` show together what the start shows, they are for each value at least as many as the runs of `x₂` | 187 |
| `Weighed₂` | All runs of `x₂` show one value. With a weight for each side of a choice, ends that are too few are also too light, and light ends often show a chosen tree | 57 |
| neither | | **0** |

So all 1,161 environments of step REP103's list are settled. The theorem for all environments is still open: section 5 has an environment with five runs that neither condition covers.

**Axioms:** `propext` and `Quot.sound` at most, pinned.

## 2. Why

As before, suppose that the piece `R` ends at the start, where `R'` goes on with a tree of ends `D` that has fewer ends than `x₂` has runs. Step REP113 counted the ends of both pieces, and used a number of ways to read `x₁` that only few runs of `x₂` leave.

**The obstruction.** In `fork` two of the four runs leave two ways each. Three ends that leave two ways each show what the start shows. A count can't tell behind which run such an end lies, and the inequality of step REP113 fails: `2 * 3 ≤ (4 - 3) * 3`.

**The step.** The tests give more than equal numbers. They give equal trees, with a left and a right side at each choice. So let each side have a weight, and let an end count with the product of the weights on its way. All equations of step REP113 hold for any weights:

1. The equations for one piece need one new property of the environment, `Fair`: with these weights each value of `x₁` weighs the same before and after `x₂`.
2. The equations between the two pieces need nothing new, since equal trees have equal weights.
3. Where `R` ends and knows `x₂`, and `R'` goes on, `R` has fewer own runs without `x₁`, for any weights (`par_less`). Step REP113 had this for plain numbers.

An end behind a heavy run now differs from one behind a light run. In `fork` let the second side weigh six times the first one. The four runs weigh `49`, and those that leave the tree of the first run weigh `7`. The three ends weigh `13`, and `7 * 48 ≤ (49 - 13) * 13` is true. All other ways to show the start pass as well.

An end is also known by the tree that it shows (`hits`), and not by the size of this tree.

**`Full₂` is much simpler.** The ends of `D` cut the tree that the start shows into parts, and each part is what a run of `x₂` leaves, or a leaf. There are finitely many such ways, and `tiles` lists them. Step REP103 asked for the same of all states, which no program can check directly. `Full₂` also uses that `D` lies behind a part of `x₂`, which step REP113 proved and used for one kind only.

## 3. Coverage

| | Python (`cover.py`) | Lean, interpreted (in the build) | Lean's kernel (`Kernel.lean`) |
| --- | --- | --- | --- |
| settled by step REP113 | 917 | 917 | |
| never too few ends (`Full₂`) | 187 | 187 | |
| weights (`Weighed₂`) | 57 | 57 | |
| open | 0 | 0 | 0 |

* The Python program shares no code with Lean, and the Lean list of the environments was written again.
* The kernel proves `covered`: each of the 1,161 is of one of the kinds. That took two minutes, so this file is not a part of the build.
* Of the 187, 93 have one value and 94 have both. The 94 are all environments of `swapped`'s kind.
* Six choices of weights are enough for the 57 (`scales`), all with the weights 1, 3, 4 and 6.

## 4. Examples and controls

All choices are at place 1, in the environments and in the pieces.

* `fork_shared`, `fork_thrice`: two pieces with tosses before, between and after their reads, and an importing client that runs them three times.
* `bend_weighed`: `bend` with equal weights, so the count of step REP113 for it is a special case.
* `fork_equal`: `fork` with equal weights fails for each run, and `Full₂` fails as well. `fork_loads` has the numbers above.
* `swapped_scope`: no weights do for `swapped`, whatever they are, since `x₂` shows both values. `swapped_full`: the list of ends settles it.
* `fork_apart`, `fork_client`: a pair that `y12` and `yy` tell apart, and a client that shows the difference.
* `no_zero`, `fork_wrong`: a weight of zero, a wrong run and weights on the wrong side are refused.

## 5. What is left

**The open lemma** (`Rest`) is that of step REP113 for environments of none of the kinds in `More`. `rest_iff` proves that it is all that is left.

**The first unmet obligation is `five`**, with five runs that show one value (`five_open`). `x₂` waits for a second draw on either side, and for a third one after `false`, `false`. `x₁` waits for the same draws, and for one more after `false`, `true`. No weights up to 12 satisfy the condition there.

**How much, finite.** `cover.py --five` lists environments with five runs, each choice of `x₂` a draw of its own. Of the 1,330 with one value, 836 satisfy `Full₂`, 430 have weights up to 12, and **64** are open. In a trial outside this change I also gave each tree a factor of its own, up to 4, with weights up to 24. This condition holds for 11 of the 64. I didn't prove that it is sufficient.

In the 64 I don't know if a pair exists that the nine tests miss. An open environment is no counterexample.

## 6. Recommendation

* For two fields the nine tests may take the place of step REP70's ten in all environments of the kinds in `More`. In the open case keep the ten.
* A next step would look for a bad pair in `five` with step REP113's solver, before more proof.
* No change to a procedure, command or default is proposed.

## 7. Limits

* Two fields of one bit, and a piece that gives a bit.
* The 1,161 environments have at most four runs of `x₂` and at most three further choices of `x₁`, and `x₁` always shows the same value.
* `Weighed₂` has one weight for each side, the same at each place. The theorem `enough_weighed` allows a weight for each place.
* **Trust.** As in steps REP18 to REP113: the theorems are about C6's source language and its translation, not about CLeaP's generator (REPORT-C6).

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP122Runs
lake env lean scripts/rep122/Kernel.lean   two minutes
python3 scripts/rep122/cover.py            less than a second
python3 scripts/rep122/cover.py --five     three seconds
```

**Shared files changed:** none. The five modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
