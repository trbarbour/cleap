# Report M205: evidence about the divided guards is evidence about the written ones

Brief: `doc/TASK-LEAN-AFTER-1508.md`, M205. Base: main 001d8780 (#1569). Proofs: `Cleap/Bridge/M205Lift.lean`, checked examples: `Cleap/Tests/M205Tests.lean`.

## Result

`#logic_neg_find` divides each guard by the common divisor of its coefficients, searches the divided guards, and rewrites what it finds as a derivation from the guards as written (`M174Divide.lift`). Until now nothing was proved about this last step. **It always works**:

> `lift_check`: if the ordinary check accepts a derivation from the divided rows, it accepts the lifted one from the rows as written.

**There is no other premise.** The rows may have any width, the numbers any size, and the derivation may come from any round, not only from the first.

It follows that whatever the command's two searches find, the check on the rows accepts (`command_accepted`). Together with step M196: if no fractions of 0 or more satisfy the divided guards and the request has room, there is a "no" and accepted evidence for it, and
both are known without running anything (`Room.accepted`).

The proofs use `propext` and `Quot.sound` only. No command, limit or trusted rule changes, and there is nothing to decide.

## 1. How it is shown

1. Each division is a right line: the common divisor leaves no remainder (`divided_right`).
2. A source that was a divided row names its division now, and one that was a line names the line further down. It finds the same row (`find_source`), so each sum and each later division gives what it gave (`derive_source`).
3. Lines that the end doesn't need are left out. This is done by `M30Bound.pruned`, which had no theorem. It does the same as step M101's `prune`, which has them (`pruned_prune`), where every line names earlier ones only.

## 2. Width

A row with too many or too few coefficients is divided as well, and the check would refuse that line. In `wide_moved` the lifted derivation has such a line at first: "line 2, a row of width 2". **It is always left out**: a right line never names a malformed row, so nothing needs its
division. If the evidence does name the malformed row, it is refused before the lift and after it (`wide_named`).

So step M196's premise on the width is needed to find a contradiction, and not to lift it.

## 3. Valid is one thing, and finished in time another

`check` is a function without limits, and the theorem is about its result. The command has limits of its own, and they can only stop it:

| | says | can it contradict `lift_check`? |
| --- | --- | --- |
| `check` | accepted, or why not | no |
| `checkWithin` (step M66), a check with a limit on the length of the numbers | the same, or "too long" | no: if it ends, it is `check` (`M66Width.checkWithin_made`) |
| Lean's own check of the result in the command | accepted, or out of time or heartbeats | no, but nothing is proved about how long it takes |

`stop_isnt_refusal` has evidence that is accepted, and that a limit of 128 bits stops. The lifted evidence for the same rows is accepted within the 128 bits.

The lift itself makes evidence longer: by one line for each divided row that is used. The numbers in the other lines stay as they were.

## 4. The examples of the brief

All are run by the kernel (`moved`). In each the derivation from the divided rows is accepted for those, **refused for the written ones**, and accepted for the written ones after the lift.

| example | lines before and after the lift |
| --- | --- |
| half units: `2x ≤ 1`, `1 ≤ 2x` | 1, 3 |
| mixed signs: `6x + 5 ≤ 10y`, `10y ≤ 4x + 1`, `y ≤ x + 3` | 1, 3 |
| a malformed width: half units and a row with two coefficients | 1, 3 |
| a later round: `3x = 3y`, `5x + 5y = 5` | 3, 7 |

Controls: a wrong derivation stays wrong (`wrong_stays`), and without the divisions the sum doesn't follow (`undivided`).

## 5. What isn't shown

- **First unmet obligation**: a bound for the time of Lean's own check from the size of the evidence. Then "has room" could also promise that the command ends with an answer within its heartbeats.
- That the search finds a contradiction which needs a later round. This theorem lifts one when it is found. Step M204 looks at the first missing lemma there.
