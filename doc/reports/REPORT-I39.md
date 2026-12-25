# Report: step I39 (a clean control for two self-tests of the registration check)

25 December 2026 · Claude for Timothy Barbour · Brief: "I39" in `doc/TASK-LEAN-AFTER-562.md` · Scripts `scripts/i39/` · Trace `doc/trace/I39.md` · Base: `d99d0331be06b63dde9e9b9e9cc046488e780a86` · Lean 4.36.0

## 1. Answer

`#registration_complete` must refuse a generator command that has no fixture, and a generator module that isn't imported. The self-tests C3 and C3b of `scripts/checks.d/060-E5-registration.sh` check this on a changed copy of the fixtures.

**Lean refuses that copy before anything is changed, for three separate reasons.** The copy has too few imports, another module name, and Lean's options in place of ours. Each reason accounts for its own errors, and with all three repaired the copy is accepted. On the repaired copy C3 and C3b each give exactly one error, the intended one.

**The fault matters.** If the check had only reported its faults and no longer refused, C3 would still have passed (section 4). No other test of the gate would have noticed.

**The gate is repaired.** Tim approved it on 25 December. It now imports the fixtures and doesn't copy them, so the three reasons can't arise. It first requires that the unmodified file is accepted, and then that each change gives its own fault and nothing else. The whole check file takes 7 s in place of 68 s on this machine (one run each).

**One test moves to another CI group.** `141-CB1-store.sh` goes from group b to group c, where the shorter file leaves room. Step I40 estimates that the two changes together save about 20 of the 440 seconds of checks for a Lean landing. That is a calculation from recorded runs, not a measurement.

Sections 2 to 4 describe the gate as it was at the base.

## 2. What the 57 "errors" were

REPORT-I32, section 6, said that the unmodified copy gives 57 errors and C3's copy 58. More exactly, the unmodified copy gives **five** errors under our options. Four are texts that differ from what `#guard_msgs` expects. The fifth is the refusal by `#registration_complete`, which lists 57 faults. Of these, 50 are modules that the copy doesn't import, and 7 are commands or attributes whose fixture it doesn't have.

The list grows with the library. At the base of this step it has 66 lines: 59 modules, and the same 7.

## 3. Where each error comes from

`scripts/i39/study.py` varies one thing at a time. "Name mismatches" and the like are counts of Lean's errors. The faults are the lines of the one refusal.

| Imports | Module name | Options | Exit | Text mismatches | Other errors | Faults |
| --- | --- | --- | --- | --- | --- | --- |
| the gate's three | `_stdin` | Lean's | 1 | 9 | 1 | 66 |
| the gate's three | `_stdin` | ours | 1 | 4 | 0 | 66 |
| the gate's three | its own | Lean's | 1 | 7 | 1 | 66 |
| the gate's three | its own | ours | 1 | 0 | 0 | 66 |
| `E9Tests`', without `E8Tests` | `_stdin` | Lean's | 1 | 9 | 1 | 0 |
| **`E9Tests`', without `E8Tests`** | **its own** | **ours** | **0** | **0** | **0** | **0** |
| `E9Tests`', all | its own | ours | 1 | 36 | 65 | 0 |

The first line is the gate as it was.

- **The faults come from the reconstruction.** Since step E9.1 the real check runs in `Cleap/Bridge/E9Tests.lean`, which imports the newer generator modules and their fixtures. The gate rebuilds that situation from the older file `E5Registration.lean` and three imports, written by hand. Each new generator module since then went into `E9Tests` only.
- **Four mismatches come from the module name.** `lean FILE` calls the file `_stdin`. The expected texts contain private names, which contain the module's name, and one message prints it.
- **Seven mismatches and the remaining error come from the environment.** `lake env lean` leaves out `backward.match.sparseCases = false` of our lakefile, so Lean declares extra auxiliaries. Two of the seven also depend on the name, which is why the first line has 9 and not 11.
- **The fixtures have no fault of their own.** Their text is unchanged in the accepted copy.
- **The copy can't simply take all imports of `E9Tests`.** One of them, `E8Tests`, imports the original of the copied file, and then every declaration exists twice (last line).

## 4. C3 and C3b on a clean control

| Copy | Change | Result |
| --- | --- | --- |
| accepted copy | C3: the fixture of `elabLogicTier` records nothing | one fault: that command has no fixture |
| accepted copy | C3b: `import Cleap.Bridge.ReachSupp` removed | one fault: that module isn't imported |
| accepted copy | C3, with a check that reports its faults and doesn't refuse | exit 0, so the defect shows |
| the gate's copy | C3 | 67 faults and 10 other errors; the gate passes |
| the gate's copy | C3b | 67 faults and 10 other errors; the gate passes |
| the gate's copy | C3, with the check that doesn't refuse | exit 1 because of the other errors; **the gate passes** |

So the old gate did show that the check *names* the missing thing: the message is absent before the change. It didn't show that the check *refuses*.

## 5. The new test

A run of the repaired copy takes about 50 s, because it builds every fixture again. That isn't needed. The new file has three parts:

1. the imports of `E9Tests.lean`, read from it, so a new generator module arrives by itself;
2. the one fixture that `E9Tests` holds and that no imported module holds, `elabLogicPairShape`;
3. `#registration_complete`.

The imported fixtures keep their name and the options they were built with. A run takes under two seconds. C3 makes the one fixture record nothing. C3b drops the import of `Cleap.Bridge.BagObserve`, which no other import brings in.

`scripts/i39/control.sh` is this test by itself, with tests of its own judgement. All of these behave as they should:

| Case | Result |
| --- | --- |
| unmodified | accepted |
| C3; C3b | refused, each for its own fault alone |
| an unrelated error, alone or beside C3 | refused by Lean, not taken for C3 or C3b |
| started outside the project | Lean never starts, and its exit code looks like a refusal; not taken for C3 |
| the script itself started outside the project | the same results |
| a check that reports and doesn't refuse | not taken for C3 |
| the fixture restored | accepted, the file equal to the first one |

I also tried the new check file on disposable copies. It passes, and it fails with a clear text for an unrelated error in the control, for a change that changes nothing, and for a check that doesn't refuse.

**The options no longer matter to this test**: `lake lean` and `lake env lean` both accept the unmodified file. The gate keeps `lake env lean`, because `lake lean` also prints the output of the imported modules.

**What it costs.**

- C3 and C3b use another command and another module than before. The code that decides is the same: a comparison of the list of entry points with the list of checked ones.
- The fixtures are no longer built a second time by the gate. `lake build` builds them, under our options, and with their expected texts.
- If a later step puts a second fixture straight into `E9Tests`, or makes another module import `BagObserve`, the test fails and its text says why. The person who does so has one line to change.

## 6. Limits

- These are finite tests of a command, not a proof about it.
- The times are single runs on a shared machine with four cores.
- The library, the fixtures and the registration check itself are unchanged. CI runs the gate, not `scripts/i39/`.
- `scripts/i32/drivers.tsv` has no lines for these scripts, since that table belongs to I32.

## 7. To repeat it

```
lake build && lake test
bash scripts/i39/control.sh          # section 5, 10 s
python3 scripts/i39/study.py         # sections 3 and 4, 2 to 5 minutes; writes results.tsv
bash scripts/checks.d/060-E5-registration.sh
```
