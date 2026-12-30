# Report: step REP165 (the same tree goes on for both pieces)

29 December 2026 · Claude for Timothy Barbour · Brief REP165 of the work packages after #1379 (`TASK-LEAN-AFTER-1379.md`, #1440) · Base: step REP164 (#1472) on `792233c37b65f754441c27bf58c994f6867b4e09` (`main` with #1437) · Lean 4.36.0 · Module `Cleap/Bridge/REP165Ends.lean` · Tests `Cleap/Tests/REP165Six.lean` · Programs `scripts/rep165/` · Trace [REP165](../trace/REP165.md)

## 1. Answer

**All ten environments of the brief are settled, for pieces of any length: nine tests are enough.** The same condition settles the other four that step [REP164](REPORT-REP164.md) left open. So none of the 7,014 environments with six runs is left, and none of those with five.

| What step REP164 left open | Environments | Settled now |
| --- | --- | --- |
| the same tree goes on for both pieces | 10 | **10** |
| only one piece ends at the start | 2 | **2** |
| both of these, or the first one and a piece that ends elsewhere | 2 | **2** |

The three environments of step REP155 where the piece that goes on ends elsewhere were settled by step REP164.

**Axioms:** `propext` and `Quot.sound` at most.

**One condition is now enough for all 7,014, and it has no weights.** The conditions of steps REP113 to REP164 aren't needed for them any more.

## 2. The argument

Two pieces `R` and `R'` pass the nine tests, `R` ends at the start, and `R'` goes on there with the tree `D`. The ends of `D` leave a tree `q` for `x₁`. The earlier steps counted all runs of the pieces, and these equations have a solution.

1. **A piece ends where `q` is left whenever it has read `x₂`, not `x₁`, and the run of `x₂` left `q`.** The number of these ends is an equation (`hits_start`). It was only a bound before.
2. **Each of these ends has a place in the tree of the other piece.** There are two possibilities (`Places.meet`):
   * **Both pieces end there.** The second run of `yy` then does the same for both. So they have equally many own runs without `x₁` (`same_skips`), and they do the same behind `q`. If the same tree went on for both pieces, they would now give the same tree at the start (`same_met`). If different trees went on, they would differ in too many places (`differs_not`, by step REP155's `beyond_le`).
   * **It lies in a tree that goes on** where the other piece ends at the start. If all of them do, this is one more equation for each piece, and the counts have no solution (`lone_met`, `twin_met`).

In the ten environments `D` has three ends which all leave `q`, and one of the six runs of `x₂` leaves `q`. By the older equations the two pieces together have three ends at the start for every two other own runs without `x₁`. By the new ones they have three such runs for each end at the start.

**A second run separates the cases, a second read alone doesn't.** `second_run`: one piece gives `false`, the other one reads `x₂` and gives `false`. In two of the fourteen environments and in `pair` the kernel checked that of the nine tests only `yy` tells them apart.

## 3. The condition

`Blocked` is about one tree with too few ends. It looks at all trees of one piece with as many ends (`Level`), at all trees that could go on for the other piece (`Clash`), and at ends elsewhere (`halt`). For the last one step REP132's condition was too strong by one: a piece that ends elsewhere has other own runs than those that end at the start (`barsLe_not`). `Met` asks for this for each tree with too few ends that is `Held` (step REP164). Each end counts once.

## 4. Coverage

`scripts/rep165/ends.py` shares no code with Lean.

| Runs of `x₂` | Environments | Settled by step REP164 | Settled by this condition alone |
| --- | --- | --- | --- |
| 3 | 42 | 38 | 42 |
| 4 | 240 | 232 | 240 |
| 5 | 1,330 | 1,292 | 1,330 |
| 6 | 7,014 | 6,902 | **7,014** |
| 7 | 36,036 | 35,864 | 36,010 |

* Lean's interpreter computed `Met₂` for all 7,014 environments with six runs, and it holds for each. The program says the same.
* The kernel has a proof of `Met₂` for each of the 112 environments with six runs that step REP164's condition leaves (`scripts/rep165/Kernel.lean`, under three minutes). It has one of `Free₂` for each of the other 6,902 (step REP164). So the kernel has checked all 7,014.
* The two environments with five runs that step [REP132](REPORT-REP132.md) left open are settled in the build (`pair_met`, `other_met`).
* The lines for three, four and seven runs, and the number for all of five runs, are the program's alone.
* In a trial `Kernel.lean` refused a line that came twice and one without six runs.

## 5. The search, and its bounds

Step REP143 found no pair in any of the 14 with up to 5 tosses on a way. Before the proof I went on with step REP132's program in two environments, and found none either.

| Environment | Tosses on a way |
| --- | --- |
| form 20, `(1,0,0,1,1,1)`, one piece ends at the start | up to 7 |
| form 5 with five runs, `(0,1,2,0,1)`, the same tree goes on | up to 7 |

The searches for 8 tosses were stopped without an answer. The proof doesn't use any of this, and makes a longer search pointless.

**The control:** without `yy` the solver finds the pair of `second_run` at once in all 14.

## 6. Examples and controls

* `last_same`, `last_thrice`, `even_same`, `pair_same`: pieces with tosses before, between and after their reads, and an importing client that runs them three times.
* `last_apart`: a pair that `y12` and `yy` tell apart.
* `some_trees`: there are trees of one piece with too few ends here. So the condition isn't true for want of one.
* `strict`: step REP132's `Bars` fails where `BarsLe` holds.
* `seven_open`: two environments with seven runs where the condition fails, and one where it holds.

## 7. First unmet obligation

With seven runs 26 of 36,036 environments don't meet the condition. I haven't tried the older conditions on them.

* In 20 of them two trees with equally many ends differ in too few places for `Differs`.
* In 6 the counts allow that only one piece ends at the start.

That isn't a counterexample. I recommend no step for them now, because a general theorem would say more than another count: `Met` has no bound on the number of runs, and a proof that it always holds, or a list of when it doesn't, would end the counting.

**Recommendation.** For two fields with one value each, nine tests may take the place of step REP70's ten wherever `Met₂` holds. The tenth test stays in all other environments. No change to a procedure, command or default is proposed.

## 8. Limits

* Two fields of one bit, and a piece that gives a bit. All runs of `x₂` show one value, and `x₁` always shows the same value too.
* The limits of the 7,014 environments are those of step REP143: two further choices of `x₁` at most after a run, and four in all. The theorem itself has no bound on runs or lengths.
* **Trust.** As in steps REP18 to REP164: the theorems are about C6's source language and its translation, not about CLeaP's generator (REPORT-C6).

## 9. Checks and reproduction

All with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP165Six                                            half a minute
python3 scripts/rep165/ends.py --runs 7 --open                              ten seconds
python3 scripts/rep165/ends.py --certificates /tmp/met.txt                  a second
REP165_MET=/tmp/met.txt lake env lean scripts/rep165/Kernel.lean            three minutes
```

**Shared files changed:** none. The modules are registered as examples by files of their own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
