# Report: step V28 (the matcher, written and compared)

24 December 2026 · `doc/TASK-V28.md` · Both parts done.

A step of `List.filter`'s class delays its calls and hands them to a matcher. Whether the matcher runs the selected one once was the class's own check, and nothing behind it would have noticed a slip. Now the class writes the matcher, and the validator compares every arm of it. With the class's check left out, each of 18 altered units is refused. No verdict on a unit of the tree changed.

## 1. What changed

- **The class writes the matcher (V28.1).** `V28Write.matcherArms` gives the arms of `M.G` and `M.L`, one for each constructor, from the two names and the class's types. It never looks up what the names stand for.
- **The validator compares (V28.1).** `PairGen.functionArms` reads a function's unfolding equation as one match on one of its variables, with nothing outside it. `functionFault?` compares each alternative with the written arm, by the comparison of step V27. An arm that is missing, one too many, or written twice is a refusal.
- **The validator finds what has to be written.** The brief leaves the list of functions to the class. A writer that forgot the matcher would then have gone unnoticed, so `unwritten?` reads it off the arms: every function that is handed something that may run a call has to be written too, unless it is one whose calls the checks already model (`modelledConsumer`: a choice, a type's narrowing). It goes on through the written functions, so `M.G` is found from `M.L`.

## 2. What is trusted (U6)

| | Before | After |
| --- | --- | --- |
| Validator, Lean's kernel, register of generated proofs | Yes | Yes |
| What the class states of a unit (`oblType`), and the dispatcher | Yes | Yes |
| The writer of the arm | Yes | Yes |
| The writer of the matcher | There was none | **Yes**, for the text. Not for which functions are written |
| The class's check of the matcher (`checkMatcher`) | Yes | **No.** It gives the better reason |
| The class's checks of the other arms and of the unit's fuel level | Yes | Yes |

The check of the matcher drops out because it has nothing that the comparison lacks. It compares the matcher with the right sides of `IsCaseBoolG` and `IsCaseBoolL`, and accepts an arm that is one of them as an expression. `V28Tests` shows that the written arms are those right sides, all nine. So a matcher that passes the comparison passes the check. The converse fails, on the safe side: see section 4.

## 3. Tests

Each altered unit differs from a good one in one place. The checker in the test hands over what was read of the good unit, with the altered one's sites. Where the kernel takes the good unit's theorem for the altered one, no value tells the two apart, and the test confirms that it is accepted once the comparison is taken out. (Two can't be tried that way, since the validator can't take their text apart: the run before the match, and the one arm for all other values.)

| Test | Altered | Result |
| --- | --- | --- |
| T1 | The first arm runs twice | Refused by the arm for `false`. The kernel takes the theorem. The equal values and unequal ticks are in `V27Tests` (T2) |
| T2 | The second arm twice; both run; exchanged; twice under a choice only; a run beside a failure, hole, guard or cut; a run before the match; one arm for all other values | All refused. The kernel rejects the theorem only for the exchange |
| T3 | Another scrutinee; the continuations exchanged | Refused by the comparison of the unit's arm |
| T4 | The matcher's fuel level calls the level twice, runs a call beside it (at no fuel, or for the level below), hands it another fuel, or another level below | All refused. The kernel rejects only the other level below |
| T5 | None | The pins of `V24Exception` stand: four units keep the exception, and no other gains it |

A writer that gives no function, leaves out `M.G` or `M.L`, or gives an arm too few or too many is refused as well.

## 4. Choices

1. **Arms by constructor, and not whole bodies.** U1 has the bodies as closed terms. A compiled body goes through an auxiliary match function whose name belongs to the unit (`List.filter.M1.L` uses one made for `List.append`). The writer would have to look at the body to know it. So it gives one closed term for each constructor, and the validator takes the match apart.
2. **The comparison refuses one matcher that the class accepts**: one whose last alternative is `_` where the lifter writes `.cut`. It runs what it should. No unit of the tree is written so.
3. **A class hands over all that it writes in one expression** (`G3Text`), as step V26 did for the statement and its data.
4. **Edited outside the brief's list:** the hand-made checkers in `V24Exception.lean`, `V26Tests.lean` and `V27Tests.lean`, which have to write a matcher now. No pinned text moves there.

## 5. Events (U7)

"Runs" here are the events of the term's evaluator (`V27Runs.Event`): a call at a site of the step's supply. They aren't the events of step C6.

## 6. What is left

The other arms and the fuel level of the unit itself still rest on the class's checks. The reader of this step, `functionArms`, is general enough for both: the unit's fuel level is one match on its fuel, and the other arms are alternatives of the match whose `cons` arm is compared already. I haven't tried either.
