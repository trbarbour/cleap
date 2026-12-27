# Report: step REP80 (two fields: do nine tests with two runs decide)

26 December 2026 · Claude for Timothy Barbour · Brief REP80 of the work packages after #867 (`TASK-LEAN-AFTER-867.md`, #928) · Base `4aa6f7cb677c481729534eec5c2d46e133c91229` (`main` with #898, step REP70) · Lean 4.36.0 · New modules `Cleap/Bridge/REP80Trees.lean`, `REP80Nine.lean`, `REP80World.lean`, `REP80Pieces.lean`, `REP80Programs.lean` · Tests `Cleap/Tests/REP80Decide.lean` · Trace [REP80](../trace/REP80.md)

## 1. Answer

**Yes, under one condition on the environment. Without it the question is open**, and reduced to one precise lemma.

A program is an environment of two shared bits, `x₁` and `x₂`, and a piece that gives a bit and may read them. Step REP70 asked whether these nine tests decide: `1`, `2`, `12`, `21y`, `1y`, `1y2`, `2y1`, `y12`, `yy`. Here `2y1` stands for `x₂`, then a run of the piece, then `x₁`, and `yy` runs the piece twice.

**The condition** (`Leaves₂`): `x₂` needs no choice at the start, or some run of `x₁` leaves a choice in `x₂`. It is about the first program's environment only.

| Claim | Status |
| --- | --- |
| With the condition, agreement in the nine tests gives agreement for **every client**, whether it shares the result or runs the piece at each use, also with two different environments | proved (`nine_decide`) |
| The first run may touch both fields | proved, no restriction on the piece; example `touching` |
| Agreement in all 34 tests of step REP70 is agreement for every client, without a condition | proved (`all_decide`) |
| None of the nine can be left out, also where the condition holds | proved (`needed`) |
| Without the condition: the nine decide exactly if the lemma of section 4 holds | proved (`remaining_iff`) |
| That lemma | **open**; no counterexample in finite searches (section 5) |

**Axioms.** `propext` and `Quot.sound` at most, pinned for four theorems.

## 2. Two numbers and two meanings of "decide"

* **Ten of fifteen** (step REP70, `least_ten`): the tests are the orders of `x₁`, `x₂` and one *shared* result. Ten are the least number.
* **Nine of 34** (`least_nine`): the tests may also run the piece twice. No fewer than nine give agreement in all 34. That lower bound holds without the condition. If only environments with the condition count, this step shows that no test of *this* list can be left out. It doesn't show that no other, shorter list exists there.
* **The catalogue and every client.** Step REP70 measured its 34 tests only against each other, which could have been less than agreement for every client. It isn't: agreement in all 34 *is* agreement for every client, for all programs (`all_decide`). The reason is simple. One run of the piece is a shared result that is used once, so the ten tests are among the 34. So "the nine imply the catalogue" and "the nine decide every client" are the same question, and it is open only without the condition.

## 3. Why the nine tests are enough

1. **One environment.** The nine tests show that no client tells the environments apart: `1`, `2` and `12` are among them, and `21` follows from `21y` by step REP70's `order_from_result`. So the second piece moves to the first environment. Then only `y` and `2y` are missing from the ten.
2. **Trees.** In one environment, every piece is a finite tree of own tosses and questions for fields. Both runs have the same tree (`tr_reads`). What a client sees is a tree of choices (`run_sees`).
3. **The count that step REP70 lacked.** Let one field be known, and let the other one be open, with `χ` ways to read it. Let `U` be the number of runs of the piece that never ask for the open field. Let `F` be the number of runs if the open field is read first. Then the piece has `N` runs, with `N + U·χ = U + F` (`size_run`): a run that never asks counts once in `N`, and `χ` times in `F`. `U` depends on the piece and on the value of the known field, and not on the state of the environment. This ties the runs that start in different states together.
4. **`y`.** Compare the two pieces from the start. The danger is that one of them ends where the other one goes on. With `x₁` known at that end this can't be, by `1y`, `1y2` and `yy` (`stop₁`). With only `x₂` known, the piece that ends has fewer own runs without `x₁` (`stop₂`). So for each value of `x₂` one side has all the extra ends. But the number of ends with this value goes the other way, by the count of (3) (`cnt_ge`). So there are no extra ends (`rel_of_par`, `result`).
5. **`2y`.** Either some run from the start ends in the state after `x₂`, with `x₁` open, and then `yy` shows a second run from there. Or both pieces read `x₁` whenever they go on, and then `2y1` says the same as `2y` (`after₂`).

**Where the condition is used:** if one piece always reads `x₂`, the other one has to do so as well (`know₂`). `1y2` shows this only if some run of `x₁` leaves a choice in `x₂`.

## 4. What is left

**The remaining lemma** (`Remaining`). *Let `x₂` wait for a choice at the start, and never after a run of `x₁`. If two pieces agree, in this one environment, in `21y`, `1y`, `1y2`, `2y1`, `y12` and `yy`, they agree in `y` and in `2y`.*

`remaining_iff` shows that this is all: the nine tests decide for all programs exactly if it holds. The simplest such environment has two names for one coin (`not_leaves`).

**First obstruction.** There `1y2` says no more than `1y`, because after `x₁` nothing is left of `x₂`. So no test shows directly whether a piece has read `x₂` on a way that hasn't read `x₁`. Only `yy` and `2y1` do so, mixed with the piece's own tosses. The count of section 3 then allows for both signs, and step 4 breaks down. I have neither a proof nor a counterexample.

**The mirror image** isn't formalised. By symmetry, the list with the fields exchanged should decide if some run of `x₂` leaves a choice in `x₁`. So neither list would cover the environments in which both fields wait at the start and each one settles the other.

## 5. Evidence for the open case, finite

`scripts/rep80/settled.py` shares no code with Lean. All of this is exhaustive within its bounds, and says nothing beyond them.

* **All small pieces:** 416 environments outside the condition, with at most two tosses in each field, and 959 pieces with at most four questions and tosses and one result. The nine miss no pair.
* **With a solver:** the two pieces are unknowns, with a bound on their own tosses on a way. All values are the same there, so only the tosses are seen. For three environments outside the condition no pair exists up to the bounds of the script: four, four and three tosses. An earlier version of the same encoding went to six tosses in the second environment and five in the third, with the same answer. Pieces of that depth are far beyond a plain search.
* **Controls:** with a test left out, the solver finds a pair in three cases, and the separate reader confirms that exactly this test and `y` tell the pieces apart. The nine pairs of `needed` are read again as well.

## 6. Recommendation

* **For two fields, the nine tests may take the place of REP70's ten where `Leaves₂` holds**, and where running the piece twice is cheaper than one more test with a shared result. The condition is easy to see for independent fields.
* **Otherwise keep the ten**, which need no condition.
* No change to a procedure, command or default is proposed.

## 7. Limits

* Two fields of one bit, and a piece that gives a bit.
* **Trust.** As in steps REP18 to REP70: the theorems are about C6's source language and its translation, not about CLeaP's generator (REPORT-C6).

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP80Decide
python3 scripts/rep80/settled.py              two minutes; the solver part needs the package python-sat
```

**Shared files changed:** none. The six modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
