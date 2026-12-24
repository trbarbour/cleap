# Report: step V30 (the premises of the filter exception, tested)

24 December 2026 · `doc/TASK-LEAN-AFTER-451.md`, V30 · All three items done. Started from main e9da3fd6. Production is untouched: this step adds a harness, a model with proofs, and a script.

**The class's own checks can't all leave the trust list yet. This corrects REPORT-V29.** That report argued that a unit which passes the validator's comparison passes the old checks of its other arms and its fuel function. The argument leaves out a premise: that the written text has the same type class instances as the class's equations. There is a unit without it. The comparison accepts it, the kernel takes its evidence, and it runs calls twice. A second premise, the types of the unit's two functions, was on V29's list as untested. It is needed as well, and here is a unit that shows it.

**Production accepts neither unit.** The class's own checks still run, and they refuse both. No verdict changes.

## 1. The units and their equations

The exception admits four units in everything that the audit imports: `List.filter` and `V23Lams.reject`, `inside` and `redex`. Of 96 levels, production refuses nine others and accepts the rest without the exception (`scripts/v30/units.lean`).

For each unit, `V30Equations` reads each arm as the old check does, as the validator does, and as the class writes it, over the unit's own declared types. The three are one expression in all 32 cases. This is how they stand to the right side of the class's equation:

| Function | Matches on | Constructors | Runs | Relation to the equation |
| --- | --- | --- | --- | --- |
| `u.G` | variable 6, the list | `nil`, `fail`, `cut` | nothing | the same expression |
| `u.G` | variable 6 | `choice`, `guard` | `u.G` | the same expression |
| `u.G` | variable 6 | `hole` | `k`, the level below | the same expression |
| `u.L` | variable 2, the fuel | `Nat.zero` | `u.G` | the same but for the types of binders. **One pair is left to conversion**: the function `fun _ _ _ => cut` |
| `u.L` | variable 2 | `Nat.succ` | `u.G` | the same but for the types of binders, which the old check doesn't look at |

The `cons` arm is compared as step V27 does, and isn't among the eight. The table is the same for a hand-written unit with a predicate's type written out, and with another name for it. With the class's own spelling, all eight are the same expression.

## 2. What the old checks ask beyond the text

`V21Exact.sameRuns` runs in `MetaM`, so nothing can be proved about it. `V30Runs` has its walk as a function on a type of terms, with Lean's answers as an argument.

- **`accepts_iff`**: the walk accepts two terms exactly if every pair on a computed list is convertible.
- **`accepts_of_alike`**: two terms that differ in the types of binders alone pass, if they have equal instances, are within the limit on nesting, and unwatched terms that differ so are convertible.
- **`Alike.rename`**: that relation survives other names for constants. The class writes one text for every unit, up to names. So what holds for one unit's level holds for every unit's.
- **`idle_needs`, `busy_needs`**: the premise on conversion can't be dropped, and is asked only of a function that mentions nothing watched.

| Old predicate | Follows from the comparison? | Premise |
| --- | --- | --- |
| One match, on the right variable, one arm for each constructor | Yes | none |
| `nil`, `fail`, `cut` | Yes | none for runs. Their values are the kernel's matter |
| `choice`, `guard`, `hole` | **Only with a premise** | the written text has the instances of the class's equations |
| Fuel function, `Nat.succ` | Yes | none |
| Fuel function, `Nat.zero` | With a premise | the types of `k` convert, which follows from the type of `u.G` |
| The types of `u.G` and `u.L` | **No** | see section 4 |

## 3. The stages, each run apart

`V30Tests` runs five stages on a unit whatever the others say: the class's check of types, the elaboration of the obligation, the writer, the comparison, and the proof. A failure to elaborate is an outcome of its own. "Alone" is the validator's answer without any check of the class.

| Change | Types | Obligation | Writer | Comparison | Proof | Alone |
| --- | --- | --- | --- | --- | --- | --- |
| None; binders renamed; a predicate's type written out, or by another name | passes | passes | passes | passes | passes | accepted |
| `_` in place of `.cut` | passes | passes | passes | refused | passes | refused |
| A predicate that takes the element first | refused | no text | no text | none | none | refused |
| Supply and predicate exchanged | refused | no text | no text | none | none | refused |
| Another class for the element type, in `u.L` | refused | no text | no text | none | none | refused |
| **`u.L` returns a box, with coercions** | refused | about another function | passes | passes | passes | **accepted** |
| **The same, and opening the box runs its content twice** | refused | about another function | passes | passes | passes | **accepted** |
| The matcher returns a box | passes | about another function | passes | refused | passes | refused |
| Another instance in one call | passes | passes | passes | refused | passes | refused |
| **A newer instance for lists in scope** | passes | passes | passes | passes | passes | **accepted** |
| Another unit's level in `u.L` | passes | passes | passes | refused | passes | refused |
| Another unit's fuel function below | passes | passes | passes | refused | fails | refused |
| Another unit's matcher; the matcher by another name | passes | passes | passes | refused | passes | refused |
| A run beside `nil`; the level twice | passes | passes | passes | refused | passes | refused |
| A call at a site of its own, discarded | passes | passes | passes | refused | passes | refused |
| Another site | passes | passes | passes | refused | fails | refused |
| The fuel function not written; an arm written twice | passes | passes | passes | refused | passes | refused |
| A site left out of what is handed over | passes | passes | passes | passes | passes | refused, by the sites |

**Stale evidence.** Except for the two boxes in `u.L` and the box in the matcher, "passes" under Proof means that the kernel takes the *unchanged* unit's theorem for the changed unit. No argument about values can tell those units apart. For the boxes the evidence is a new proof.

## 4. The two missing premises

**The types of `u.G` and `u.L`.** I expected the obligation to enforce these by itself, since it applies to the unit's functions. It doesn't, because Lean may insert a coercion when the types don't fit. The obligation is then about `fun n s p x => (u.L n s p x).list`. The writer elaborates in the same scope, so it writes the coercions that the unit has. One that opens the box twice makes the level below run twice, and nothing but the check of types sees it.

*The smallest premise that suffices*: the obligation is about the unit's functions as they are. If its arguments are literally `u.L`, `u.G` and the matcher at the obligation's own type and instance, the kernel has checked that their types fit. The harness tests this in one line (`direct?`), and it refuses all three boxes.

**The instances.** The class's writer elaborates its text where the validator runs. If an instance `NonDet (List.L α)` declared later is found first, it goes into the written text, as it went into the unit. An instance whose `choice` runs its alternative twice gives every value it should. `IsFilterG` was elaborated in its own module with KicsLean's instance, and the old check wants the same one, so it refuses. The same holds for the matcher of step V28.

*A repair that suffices in the test*: write from text elaborated in advance, before such an instance is in scope, with the unit's names put in (`early`). The unchanged unit passes, and the comparison itself refuses the other. In production this would be terms elaborated once, in the class's module. It would also make "one text for all units" true by construction.

Both units need a declaration that nobody has reason to write. They matter because a check that is dropped as redundant has to be redundant.

## 5. The inclusion, with its assumptions

For a unit of the filter class, passing the comparison entails passing the old checks of the other arms and the fuel function, **if**

1. the obligation is about the unit's functions as they are, or their types are checked, as now;
2. the instances in the written text are those of the class's equations;
3. an arm nests no deeper than 200, which the written ones don't.

Given 1, the types in the arm for `Nat.zero` convert. Given 2, the written arms and the equations differ in the types of binders alone (section 1). `accepts_of_alike` gives the rest.

| Part of the argument | Kind |
| --- | --- |
| What the walk asks, what suffices for it, and that names don't matter | Proved, for the model (`propext` at most) |
| The model asks Lean about the same pairs as `sameRuns`, and answers as it does | Tested on the eight arms of the four units, three spellings, eight altered units and one with another instance |
| The written text and the equations differ only in the types of binders | Tested on every admitted unit |
| The writer gives one text up to names | Tested on every admitted unit |
| The kernel's typing of a direct obligation fixes the functions' types | An argument, not a proof in Lean |
| The readers of arms, elaboration and conversion | Trusted metaprograms |

## 6. The trust table, revised

| | REPORT-V29 | Now |
| --- | --- | --- |
| Lean's unfolding equation, `functionArms`, the comparison | Trusted | Trusted |
| The writers | Trusted, for the text | Trusted for the text, **and for the scope that they elaborate in** |
| The dispatcher and the names it derives | Trusted | Trusted |
| What the obligation says (`oblType`) | Trusted | Trusted, and it may be about a coerced function |
| The class's check of the types of `u.G` and `u.L` | Trusted, untested | **Trusted, and needed.** `direct?` would replace it |
| The class's check of the other arms | Not trusted | **Trusted for the instances in `choice`, `guard` and `hole`.** The rest follows from the comparison |
| The class's check of the matcher | Not trusted, since V28 | **Trusted for the instances** |
| The class's check of the fuel function | Not trusted | Not trusted, given the types |
| The class's reading of the source, and the obligation's proof | Not trusted | Not trusted |

**Recommendation.** Keep all of the class's checks as they are; production is sound with them against both units. If a later step is to rely on the validator alone, for example for a second class, it should first add the two repairs of section 4. Both would change a trusted check, so they are Tim's decision, and nothing here makes them. REPORT-V29 sections 3 and 4, and the comment above `G3Policy` in `PairTarget.lean` ("nothing that a unit runs is left to the checker's own decision"), claim too much until then.

## 7. Limits

- A macro or an elaborator that changes the meaning of the writer's syntax would act like the newer instance. I didn't test one. Text elaborated in advance would rule it out too.
- A function with a universe parameter that it doesn't use can't be declared by a command, so that case isn't tested.
- The altered units are hand-written after `List.filter`. The lifter's own unit after a newer instance was tested too, and the class refuses it.

## 8. Checks

On Lean 4.36.0, 24 December, at this step's sources on e9da3fd6.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 1,854 jobs |
| `lake exe audit` (which `lake test` runs) | passed: 36,790 declarations, no violations |
| `lake exe coverage --repin`, `lake exe coverage` | passed: 596 pin files agree, none of them changed |
| `lake exe inventory --write`, `lake exe inventory` | passed: 822 modules, no excepted edge |
| `scripts/check-{forbidden,trace,guard-order,classical,owner-imports,source-deps,compat}.sh`, `scripts/import-bounds.py` | passed |
| `lake env lean scripts/v30/units.lean` | four units admitted, as in section 1 |

No declaration is generated by this step, so it has no command to test for rollback. The self-tests of the checks are left to CI.
