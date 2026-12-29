# Report: step REP168 (counts for bounded recursive inputs)

29 December 2026 · Claude for Timothy Barbour · Brief REP168 of the work packages after #1379 (`TASK-LEAN-AFTER-1379.md`, #1440) · Base `792233c37b65f754441c27bf58c994f6867b4e09` (`main` with #1437), which has [REP157](REPORT-REP157.md) (#1385) · Lean 4.36.0 · New module `Cleap/Bridge/REP168Inputs.lean` · Tests `Cleap/Tests/REP168Client.lean` · Trace [REP168](../trace/REP168.md)

## 1. Answer

**The setting holds.** For every recursive text of step REP157, every known number and every choice of arguments, the premises of the counting client are proved (`Ask.setting`). So a client can take a small list of numbers, count for each of them, and add up (`total_between`).

* **The world depends on the number.** It is the list of the draws that the recursion makes for this number, each a bit. It is computed from the text, and no two draws have the same place.
* **One premise fails without care.** The program must end with a match on its answer. Without it the answer can be an unknown bit, and the runtime counts that as `false` (`open_refused`).
* **An unknown number has no world**, whatever finite types one gives to the unknowns (`no_world`). At some fuel the search goes below every type of finite depth. So the premise that fails there is `Setting.typed`.
* **An unknown number can still be compared**, assignment by assignment. If its value is d, the program says from fuel d + 2 on what it says for the known number d (`unknown_same`). That holds for every d, not only for those of the list.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The tests

The list is 0 to 3. `gate` and `step` are the texts of REP157's `gated` and `walk`, `two` and `shared` those of `both` and `once`.

**Counts** (`text_counts`), as `true`, `false`, failing. Plain functions of the draws give the same for the first three.

| Number | `gate` | `step` | `two` | `shared` |
| --- | --- | --- | --- | --- |
| 0 | 1, 0, 0 | 1, 1, 0 | 1, 1, 0 | 1, 1, 0 |
| 1 | 1, 0, 1 | 4, 4, 0 | 1, 1, 2 | 1, 0, 1 |
| 2 | 1, 0, 3 | 20, 12, 0 | 1, 1, 14 | 1, 0, 1 |
| 3 | 1, 0, 7 | not run | not run | 1, 0, 1 |

**Fuel and budget** (`step_runs`), for `step` at 1. Its 8 assignments give 4 times `true` and 4 times `false`. At fuel 0 nothing is counted at any budget. Fuel 2 gives the same as fuel 1.

| Budget at fuel 1 | `true` | `false` |
| --- | --- | --- |
| 0 or 3 | 0 to 8 | 0 to 8 |
| 5 | 0 to 6 | 2 to 8 |
| 7 | 2 to 6 | 2 to 6 |
| 9 | 2 to 4 | 4 to 6 |
| 200 | 4 | 4 |

**Failures** (`gate_runs`, `gate_dead`). `gate` at 2 fails for 3 of 4 assignments. Without knowing them the interval for `true` stays 1 to 4 at any budget. With them the count is exact. At fuel 0 a run shows no failure, since all is cut, and at fuel 1 it shows all 3.

**The number unknown to the program** (`unknown_tallies`), over all 15 assignments of `gate` with a number from the list:

| Fuel | `true` | failing | cut |
| --- | --- | --- | --- |
| 0 | 0 | 0 | 15 |
| 1 | 1 | 0 | 14 |
| 2 | 2 | 7 | 6 |
| 3 | 3 | 10 | 2 |
| 4 and 5 | 4 | 11 | 0 |

These are the sums of the counts above. The generated query `anyGated` of step REP157 gives the same table (`generated_tallies`). The bound d + 2 is 5 for this list, and here fuel 4 is enough already.

**Controls.** `cut_refused`: at fuel 0 the assignment that gives `true` is cut, so a cut isn't a failure. `outside`: with the number 4 there is one more solution, so a count says nothing about numbers outside its list.

## 3. How the premises are proved

A property that a match and the constants keep is kept by the whole recursion (`Kept.run`). Used three times, this gives that the program stays in its world, that it is good in the runtime's sense, and that no search reports a cut from fuel 1 on (`cut_free`). The meaning is that of step REP157 (`Rec.run_says`).

The premises also hold for generated queries of this form: `bothOne` is such a program at every fuel and place (`bothOne_ask`), by REP157's agreement proof.

## 4. What is not claimed

* The arguments are bits, and the number is given to the client. No search ranges over numbers.
* The failures are found by going through all assignments, not by the paths of the text.
* **First unmet obligation:** one world for a number that is chosen by the search from a small list. It needs a world whose draws depend on that choice, or one count that leaves out the draws that aren't made.

I propose no change to the library.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail` (3,794 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 109,965 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP168Client
```

The test file is checked in about 3 seconds on this machine. The two modules are registered as examples, by their own entry files. No library module, command, setting or CI file changed.
