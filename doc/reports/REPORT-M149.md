# Report: step M149 (the guards behind a list of multipliers)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-1147.md`, M149 (PR 1201) · base: main 087b1f36, Lean 4.36.0 · theory: `Cleap/Bridge/M149Multipliers.lean` · tests: `M149Tests.lean` · trace: `doc/trace/M149.md`

**For evidence of the rule `freeN`, the guards whose multiplier isn't 0 are proved to be enough.** Their numbers are those of the original term. With only these guards there is still no result, and the rule accepts the
multipliers that are left.

- **Step M140 did this for derivations.** Its first open point was the evidence of other rules, such as this one. Where both have evidence from the same guards, they show the same numbers.
- **It is simpler here.** A list has one multiplier for each guard, in their order, so a place in the list is a guard's number. No row has to be traced.
- **The list isn't always smallest**, and nothing here says that it is. No command, message, rule or default changes.

## 1. What is proved

| Theorem | It says |
| --- | --- |
| `shorter_check`, `shorter_excl` | The rule accepts the multipliers other than 0 for the term with the shown guards alone, and that term has no result |
| `others_check`, `others_excl` | The original list is accepted, and there is no result, whatever stands in the place of the guards that aren't shown |
| `places_shown` | Guard `j` of the shorter term is the `j`-th that is shown |
| `rest_at` | It has the multiplier of its own guard |
| `rest_guards` | Every guard of the shorter term is used |
| `explain_ok` | All this for what `explain` returns, after it has checked the original list |

**M122's condition isn't needed as a premise.** An accepted list has a multiplier other than 0, so at least one guard stays and no private number moves to the front.

## 2. The cases of the brief

| Case | Shown | Note |
| --- | --- | --- |
| Guards 2 and 3 are equal, 3 has the multiplier | 1, 3 | not the first equal one |
| Both have one | 1, 2, 3 | enough, and not smallest |
| The same guards in another order | 1, 2 or 0, 2 | each multiplier stays with its guard |
| An equation and its swapped copy | 1, 4 or 0, 4 | the multipliers have opposite signs. The wrong sign is refused |
| An unused guard on an undefined input | left out | with a multiplier it would be refused |
| A wrong multiplier, a wrong length, a negative one for an inequality | refused | with the reason that `#logic_neg_confirm` gives today |
| A guard of the proof is left out | refused | |
| Evidence for one value | refused | it is longer by the two rows of the value. No list is accepted for a query with a result |

## 3. What isn't shown

- **First unmet obligation:** multipliers for the guards and the value's equation (step M15). There an equation has two rows and so two places in the list, and the value may have to be shown too. `carried_source` of step M140 is
  the model for it.
- Only a `freeN` certificate at the top is covered, not one inside a case split.
- Whether and how a user sees these numbers is Tim's to decide.

## 4. How to check it

`lake build Cleap.Bridge.M149Tests`. The kernel or the type checker computes every answer in the tests. Nothing was measured.
