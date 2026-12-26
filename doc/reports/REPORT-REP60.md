# Report: step REP60 (which tests decide when the environments differ)

26 December 2026 · Claude for Timothy Barbour · Brief [REP60](../TASK-LEAN-AFTER-754.md) · Base `d5499dff` (`main` with #791, step REP49, and #796, step REP52) · Lean 4.36.0 · New modules `Cleap/Bridge/REP60Envs.lean`, `REP60Alone.lean` · Tests `Cleap/Tests/REP60Which.lean` · Trace [REP60](../trace/REP60.md)

## 1. Answer

**Yes: `x` alone, `(y, x)` and two runs decide every client, also when the two programs have different environments** (`three_tests`). And every set of the five named tests is classified (`which`).

A program here is an environment `x` of one bit and a piece that gives a bit `y` and may read `x`. Two such programs are compared, and each has its own `x`. The five tests:

```text
x        let x := d; x                          the environment alone
y        let x := d; let y := e; y
(x, y)   let x := d; let y := e; (x, y)
(y, x)   let x := d; let y := e; (y, x)
rerun    let x := d; let code y := e; (y(), y())
```

A set of tests *decides* if two programs that agree in all of them agree for every client, whether it shares the result or runs the piece at each use. **A set decides exactly if it has all of one of these three:**

| Set | Tests | Where from |
| --- | --- | --- |
| `x`, `(y, x)`, rerun | 3 | new: step REP52's pair, and `x` |
| `x`, `y`, `(x, y)`, `(y, x)` | 4 | step REP49 |
| `y`, `(x, y)`, `(y, x)`, rerun | 4 | new: does without `x` |

**Minimal for inclusion and fewest are two things.** All three sets are minimal for inclusion, and there are no others (`three_least`). Three tests are the fewest, and only the first set has three (`least_size`).

**Axioms.** `propext` and `Quot.sound` at most, pinned for eight theorems.

## 2. The example of the review

It is right (`two_tosses`, by kernel reduction, with the six runs written out). On the left `x` tosses once and the piece tosses a coin of its own. On the right `x` tosses twice and the piece asks for `x`. All values are `true`.

| Test | Left | Right |
| --- | --- | --- |
| rerun, `(y, x)`, `(x, y)` | 2 tosses | 2 tosses |
| `x`, `y` | 1 toss | 2 tosses |

So the two tests of step REP52 don't decide for two environments, and `(x, y)` doesn't help them.

## 3. Why `x` repairs it

**A piece in an environment is a client of that environment.** The program `let x := d'; let y := e'; t` is `let x := d'; u`, where `u` contains `e'` and `t`. If `x` alone agrees, then no client tells `d` from `d'` (step REP5). So `d'` can be replaced by `d` in the second program, and no client sees it. What is left is two pieces in one environment, where step REP52 applies. Nothing is evaluated for this step (`common_shared`, `common_code`).

**This holds for any types.** So what is known for a common environment carries over, if the tests of the environment alone are added. `meets_envs` says it for every family that meets the condition of step REP46, such as the 226 orders for five fields (`five_fields`). That removes a limit that step REP49 reported. The tests of the environment alone are those of step REP5, one for each order of its bits. For several fields I haven't looked for fewer.

## 4. Why the third set does without `x`

Here the environments can't be exchanged beforehand, so this needs a proof of its own (`REP60Alone.lean`).

1. By `y` and `(y, x)`, the first run ends in both programs together. After it `x` is known in both, with one value, or in neither (`after`).
2. Suppose that `x`, asked for first, ends with a value `v` in both programs, perhaps at different times. Then the run after it goes at one pace in both (`apace`). If some run asks for `x`, then there is one that finds `v`, and the *second* run after it shows this pace. If no run asks for `x`, then `y` shows it.
3. Suppose that `x` has ended in the first program and still waits in the second. By `(x, y)`, the rest of `x` and then the run look like the run alone. By (2) the run after that rest goes as the run alone. So after some tosses the run would begin again, for ever. But it ends (`late`, `no_loop`).
4. So `x` ends in both together. `(x, y)` shows its value and its tosses.

Step REP52 needed averages for a similar question. Here the lengths of single runs are enough.

**First obstruction.** Without rerun, step 2 fails where some run asks for `x`. Then `x`, rerun and nothing else can tell the programs apart: that is step REP49's pair, `needs_x`.

## 5. Why no other set decides

Six pairs of programs, each told apart by exactly the tests named. A set that decides must have one of the tests in each row, and by cases it then has one of the three sets.

| Told apart only by | The programs | Theorem |
| --- | --- | --- |
| `(y, x)` | a coin tossed before `x`, and after it | `rerun_and_two` (REP52) |
| `x`, `y` | the example of the review | `two_tosses` |
| `x`, `(x, y)` | `x` is the first of two tosses, and the second; the piece tosses before `x`, and after it | `which_bit` |
| `x`, rerun | `x` is `true` and the piece tosses; `x` tosses and the piece asks for `x` | `needs_x` (REP49) |
| `y`, rerun | ask for `x` and give `false`; give `false` | `needs_y` (REP18) |
| `(x, y)`, rerun | step REP18's pair | `needs_xy` (REP18) |

**A second reading:** `scripts/rep60/envs.py` shares no code with Lean. It finds the same six rows. Among 40,200 programs, which are 36,494 classes under nine clients, the same three sets are the minimal ones that decide. This is a finite search. It pointed to the three sets before there was a proof, and it proves nothing for all programs. The pairs are put in by hand, since small pieces miss step REP18's.

## 6. Recommendation

* **For two programs with environments of their own, test `x`, `(y, x)` and two runs.** That is the shortest list.
* If one can't ask for `x` alone, the third set serves.
* No change to a procedure, command or default is proposed.

## 7. What is left

* **Other tests** than the five, such as three runs, or a longer client that replaces two of them. The classification is about these five.
* **Several fields without tests of the environment alone:** whether section 4 has a counterpart there.
* **Several fields and pieces that run at each use:** a list with rerun, as in the first set, is known for one bit only.
* **Trust.** As in steps REP18 to REP52: the theorems are about C6's source language and its translation, not about CLeaP's generator (REPORT-C6).

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI. The new modules build in a few seconds each, and the script takes eleven.

```text
lake build Cleap.Tests.REP60Which
python3 scripts/rep60/envs.py
```

**Shared files changed:** none. The three modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
