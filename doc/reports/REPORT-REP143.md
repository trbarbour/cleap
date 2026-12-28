# Report: step REP143 (six runs with one value)

28 December 2026 · Claude for Timothy Barbour · Brief REP143 of the work packages after #1258 (`TASK-LEAN-AFTER-1258.md`, #1314) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` (`main` with #1312) · Lean 4.36.0 · Tests `Cleap/Tests/REP143Six.lean` · Programs `scripts/rep143/` · Trace [REP143](../trace/REP143.md)

## 1. Answer

**I found no client that needs the tenth test.** For 6,771 of the 7,014 environments with six runs that is proved, for pieces of any length. For the other 243 a solver found no pair of pieces with up to 5 tosses on a way, and that is no proof.

No new theorem was needed. The condition of step [REP132](REPORT-REP132.md) has no bound on the number of runs, and `Most` covers these environments once the weights are chosen well.

| Environments with six runs, all with one value | Number | What is known |
| --- | --- | --- |
| settled without weights, by steps REP113 and REP122 | 3,494 | proved, any length |
| settled by step REP132's condition | 3,249 | proved, any length |
| settled by step REP122's weights only | 28 | proved, any length |
| **open** | **243** | **no pair up to 5 tosses on a way, not proved** |

**Axioms:** `propext` and `Quot.sound` at most.

The limits are those of step REP122's five runs: each choice is a draw of its own, `x₁` has at most two further choices after each run and four in all, and `x₁` always shows the same value. Environments where `x₁` waits equally long after each run are left out, because step REP103 settles them.

## 2. Coverage

`scripts/rep143/runs.py` finds the table and shares no code with Lean. It tries all pairs of weights up to 30. Then it makes the list as short as it can.

* **The four pairs of weights of step REP132 are not enough here.** They settle 2,867 of the 3,249. One pair of its own is enough for 2,649, and no environment needs more than four.
* For `heavy` none of the older conditions holds, and neither do the four pairs. The single pair `(6, 2)` settles it (`few_weights`, `heavy_settles`).

**The kernel checks each of the 6,771.** The program writes a line with the weights for each environment. `scripts/rep143/Kernel.lean` reads the file and gives the kernel a proof of `Most` for each line. The file isn't trusted: a wrong line is refused. All were accepted, with `propext` and `Quot.sound` only. That took about 80 minutes with three processes, so it is not a part of the build.

## 3. The search

`scripts/rep143/search.py` uses the search of step REP132. It leaves out what the pieces give, so its answers hold for all of them.

| Tosses on a way | Environments with a pair | Longest search | All searches |
| --- | --- | --- | --- |
| up to 1, 2, 3 | 0 of 243 | 0.4 s | 52 s |
| up to 4 | 0 of 243 | 2.0 s | 236 s |
| up to 5 | 0 of 243 | 17.3 s | 2,035 s |

**Controls.**

* Without the ninth test, which runs the piece twice, the program finds a pair in each of the 243, with at most 3 tosses on a way.
* The two environments with five runs that step REP132 leaves open stay open with all weights up to 30, and the search with up to 5 tosses finds nothing there either. The program that makes the table fails if they are not the only two.

There was no separating pair to check in Lean.

## 4. What is left, and why

| Reason, for the 243 | Number |
| --- | --- |
| the condition would hold with weights that aren't whole, such as 1/3 and 5/4 | 85 |
| it fails with those too | 158 |

**Weights that aren't whole.** An example is `parts`. The theorem has whole weights, and one side that weighs almost nothing. Weights below one, or between one and two, are missing. I tried 19 values for each side. This is a count by the program and no proof: no theorem says yet that such weights are enough.

**Two trees with the same ways.** In `trees`, two different trees with five ends can go on, one for each piece. Their ends have the same numbers of first and second sides, in other places. So they weigh the same, whatever the weights are (`same_weight`), and no weights refute the case (`no_weights`). Step REP132 found this for one tree that goes on for both pieces, and `same_ends` compares places there. It says nothing about two different trees. Among the environments with five runs that need weights, this didn't happen.

`last` is step REP132's open environment with a sixth run. It stays open as well.

## 5. Examples and controls

* `first_same`, `heavy_same`, `heavy_thrice`: pieces with tosses before, between and after their reads, and an importing client that runs them three times.
* `first_apart`, `heavy_apart`: a pair that `y12` and `yy` tell apart, so the nine tests do see a difference here.
* `still_open`: for `parts`, `trees` and `last` the kernel confirms that the conditions fail with eight pairs of weights.
* `wrong_certificate`: weights for one environment are refused for another.

## 6. First unmet obligation

**`same_ends` for two different trees with the same ways.** This is what `trees` needs, and no choice of weights avoids it. Weights that aren't whole would be the easier step, because the equations stay the same. They need numbers whose lemmas don't use the axiom of choice, which core `Rat` does.

* In the kinds of `Most` the nine tests may take the place of step REP70's ten. In the open cases keep the ten.
* I recommend no change to a procedure, command or default.

## 7. Limits

* Two fields of one bit, and a piece that gives a bit.
* Six runs with one value, within the limits of section 1. For runs with both values nothing new is claimed.
* Lean doesn't check the solver, and the search is bounded.
* **Trust.** As in steps REP18 to REP132: the theorems are about C6's source language and its translation, not about CLeaP's generator (REPORT-C6).

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP143Six
python3 scripts/rep143/runs.py --open --certificates /tmp/weights.txt      three minutes on four cores
REP143_WEIGHTS=/tmp/weights.txt REP143_PART=0/4 lake env lean scripts/rep143/Kernel.lean      and 1/4 to 3/4, over an hour
python3 scripts/rep143/search.py 5                                         needs python-sat
python3 scripts/rep143/search.py 5 --five                                  a control
python3 scripts/rep143/search.py 3 --without-yy                            a control
```

**Shared files changed:** none. The module is registered as an example by a file of its own. No declaration is generated, so there are no pins. The list of weights is made by the program and isn't stored. No production, CI, command or policy change.
