# Report: step V31 (direct obligations and fixed templates for the filter exception)

24 December 2026 · `doc/TASK-LEAN-AFTER-476.md`, V31 · All four items done. Started from main c524fd6a, which contains #476. Production is untouched: this step adds templates, a test-only validator, a proof and tests.

**Yes, with both repairs, for everything tested.** The two repairs of [V30](REPORT-V30.md) section 4 make the meaning of the obligation and of the written unit independent of what is in scope where the validator runs. Neither is enough alone: each accepts a wrong unit that the other refuses. Together they refused every wrong unit here, without any of the class's own checks.

**Three findings about production.** Each needs a declaration in the asking module that nobody has reason to write, and no unit in the tree is affected.

1. **Production accepts a unit that it shouldn't.** Its matcher runs a choice's alternative twice. The class's check of the matcher has Lean find the instance for lists where the check runs (`V21Read.checkMatcher`), so a bad instance is on both sides of that comparison, as it is on both sides of the writer's. A macro is needed as well, to give the level's arms the right instance, since the level's check does refuse. REPORT-V30 said that production refuses both of its mutants. That holds, and this is a third one.
2. **An unrelated declaration can take the exception away from a good unit.** After a later instance for lists, or a macro for a form that the writer uses, production refuses a unit that it admitted before. The unit hasn't changed, and the writer's text has.
3. **Under a macro for `V23Rec.Obl`, production takes a theorem about another unit as the evidence.** The unit in question is sound, as the class's own decision shows. But the theorem in the result (`CheckedUnit.thm`) is about `List.filter`.

With both repairs none of the three happens. The brief leaves production as it is, so the first is pinned in `V31Tests` as it stands. Section 6 has its repair.

## 1. The direct obligation (item 1)

`V31Check.directFault?` compares the whole statement with the template `V31Templates.Statement` at five constants: `u.L`, `u.G`, the matcher, `u.occOps` and `u.occTerm`. Each has to stand bare at the statement's own element type and instance. The definitions of the last two have to be the table and the term that were handed over.

| Difference | Answer |
| --- | --- |
| Names of the two bound variables; explicit or implicit; metadata | direct |
| Eta-expansion; a redex; a definition that unfolds to the function | refused, naming the argument |
| Another instance, for one function or throughout; lists for the element type | refused; the message shows implicit arguments where only these differ |
| Another unit's matcher; the unit's function as an argument that is thrown away | refused |
| The term written out; a premise; a part of the statement; other universe arguments | refused |
| Another term or table than was handed over | refused |

The harmless wrappers are the first row and no others. A refusal in the second row is stricter than needed, since those spellings mean the same. The class states its obligation with none of them. The theorem has exactly this type, so the kernel has checked that the three functions have the types that `Obl` wants.

## 2. The templates (item 2)

`V31Templates` is a module of 26 definitions. It imports only what the class's equations and obligation are stated in. A template takes the unit's functions as variables of the class's types, so Lean has checked it for every such function. `V31Write` puts names in and elaborates nothing. It refuses a definition of any other module.

- **Coverage**: 9 arms of the matcher, 6 of the level, both fuel arms, and 6 parts from which the arm with calls is built out of the term. The other three are the two result types and the statement.
- **Free inputs**: the names of the unit's four functions; the term and the table; and the spelling of a supply's, a predicate's and a list's type, as `u.L` and `u.G` declare them. The lifter writes a predicate's type out, so the fuel arms need the spelling. It stands at binders only, and may depend on the element type and nothing else.
- **Instances**: `List.L.instNonDet`, `instOfNatNat`, `instHAdd` and `instAddNat`, and otherwise the variable's own.
- **Universe arguments**: only 0, at `List`, `List.nil`, `OfNat.ofNat`, `HAdd.hAdd` and `instHAdd`. The comparison refuses a written unit with others.

`V31Tests` pins the instances and universe arguments of every template. For the four units admitted, the written text is letter for letter that of `V29Write` in an ordinary scope.

**The comparison reads the unit.** With an unused binding put into one arm of the unit at a time, each of the 18 arms is refused, by name.

## 3. The experiment (item 3)

"Current" is production's checks. The other columns have none of the class's own checks. Each answer is also asked of `PairGen.g3Exception`, and an error is thrown where the two part. A refusal is given by its first stage.

| Unit | Current | Neither | Direct alone | Templates alone | Both |
| --- | --- | --- | --- | --- | --- |
| The four admitted units; other bound names; a predicate's or list's type by another name | accepted | accepted | accepted | accepted | accepted |
| `Nat.succ n` for `n + 1`; `_` for `.cut` | comparison | comparison | comparison | comparison | comparison |
| **`u.L` returns a box**; **the same, read twice** | own checks | **accepted** | direct | comparison | direct |
| The matcher returns a box | own checks | comparison | direct | comparison | direct |
| Predicate or supply in another order; another class in `u.L` | own checks | statement | statement | statement | statement |
| **A newer instance for lists**, hand-written unit and the lifter's own | own checks | **accepted** | **accepted** | comparison | comparison |
| **The newer instance for the matcher, and a macro that spares the level**, hand-written unit and the lifter's own | **accepted** | **accepted** | **accepted** | comparison | comparison |
| The newer instance for the matcher alone, or for the level alone | own checks | comparison | comparison | comparison | comparison |
| **A macro: a choice runs its alternative twice** | own checks | **accepted** | **accepted** | comparison | comparison |
| A macro: `n + 1` means `Nat.succ n` (harmless) | accepted | accepted | accepted | comparison | comparison |
| *A good unit, and the instance or a macro only where the validator runs* | *refused* | *comparison* | *comparison* | accepted | accepted |
| Two calls at one site | own checks | evidence | evidence | evidence | evidence |
| **The same, and the obligation is about another unit** | own checks | **accepted** | direct | **accepted** | direct |
| *A good unit, and the obligation is about another* | *accepted* | *accepted* | direct | *accepted* | direct |
| The level twice; a run beside `nil`; the matcher's arm twice; another unit's level or matcher | own checks | comparison | comparison | comparison | comparison |
| A call at a new site, discarded; another site | own checks | sites | sites | sites | sites |
| The theorem of an imported unit | evidence | evidence | evidence | evidence | evidence |
| 395 bindings more than usual, or 400 | own checks | evidence, writer | evidence, writer | evidence, writer | evidence, writer |

Bold marks an acceptance of a wrong unit, and italics the second and third findings.

- **The mutant that gives the right values.** Under the newer instance, a choice runs its alternative twice. The kernel takes the unchanged unit's theorem for it, so no value tells the two apart. It is kept as a control, as are the unit with the level twice, the box that is read twice, and the matcher that runs its arm twice.
- **Why direct obligations are needed beside templates.** The templates refuse all three boxes by themselves. They can't say whether the text that they give is a good one: with two calls at one site, only the obligation refuses, and only if it is about this unit.
- **Stale evidence.** `scripts/v31/stale.sh` compiles a unit, then its evidence, then the unit again with a change, and imports both. Lean doesn't check a theorem again on import, so a false one is in scope with the right type. All five validators refuse each of the four changed units, by the comparison or the sites.
- **Depth.** The reader of terms goes 400 deep, and both writers begin with it. At 395 more bindings the repaired validator gets to the last stage; I left the evidence out there, so this doesn't show that such a unit can be proved. The class's own reading stops at both. The model's walk refuses under a limit that is too small.

## 4. The inclusion (item 4)

**Theorem (`V31Texts.every_unit`).** Take any of the seventeen arms that are written from names and types. For every choice of names, and every spelling of the types of what is bound, the old comparison accepts the written arm against the class's equation, if

- `instances`: what is an instance in the unit's text is one in the template's;
- `types`: unwatched texts that differ in the types of binders alone are convertible.

The proof has two parts. `V31Runs.accepts_fill` gives this for any template that passes a decidable check, `fits`. The kernel evaluates `fits` on the seventeen (`rows_fit`). Fifteen are the equations' right sides letter for letter, and one pair in all is left to conversion, at fuel 0 (`rows_same`, `rows_ask`). Everything uses `propext` at most.

This is stronger than V30, which tested one unit after another. **The fragment is exact**: the model `V30Runs.Txt` of expressions, the walk of `V21Exact.sameRuns` as `accepts`, with limit 200, and the class's equations beside the one for `cons`. The arm with calls isn't in it, and neither is the class's reading of the source.

| Premise of `accepts_of_alike` | Now |
| --- | --- |
| The texts differ in binder types alone (`Alike`) | **Proved**, for all units |
| The depth is within the limit | **Proved**, for all units |
| Equal instances (inside `Alike`) | **Proved** for the templates. That a unit has no other instances (`instances`) is tested on the four units |
| `types` | The kernel's typing of a direct obligation, by an argument that isn't formalised. Lean's `isDefEq` answers in practice |
| The model is the check | Tested in V30 |
| The rows are the texts of the expressions, and a unit's texts are the templates filled | The reader `equations` is trusted. All 17 rows of each of the four units agree |

## 5. Proposed corrections

I made none of these. Both texts are shared files, and the comment is in the validator.

**The comment above `G3Policy` in `PairTarget.lean`.** Replace its last sentence, "So nothing that a unit runs is left to the checker's own decision.", by:

> What the writer gives is elaborated in the scope of the module that asks. An instance, a macro or a coercion there can change the written text as it changed the unit, and can change what the obligation is about. So the checker's own decision is still needed: for the types of the level and the fuel function, and for the instances in the level's arms for a choice, a guard and a hole. Its check of the matcher finds its instance in the same scope, and isn't independent of it (steps V30 and V31).

**Q25 in `DESIGN.md`, status of V28.** Replace the last sentence, on what stays trusted by name, by:

> *Status (V31):* what stays trusted is the two writers with the scope that they elaborate in, the statement of the obligation, the class's checks of the types and of the instances, and the validator's readers. Agreement of two texts elaborated in one scope is no evidence for their meaning. In a test, a direct obligation and templates elaborated once remove the dependence on scope. Production has neither.

**The trust account, as it would be with both repairs.** This is a proposal, and covers the filter class only.

| Part | Now, in production | With both repairs |
| --- | --- | --- |
| Lean's unfolding equation, `functionArms`, the comparison, the sites | trusted | trusted |
| The writers | trusted, with their scope | trusted, with `V31Templates` as the text to read |
| The statement of the obligation | trusted, with its scope | the template `Statement`; what is stated in scope is compared with it |
| The class's check of types | needed | follows from the direct obligation and the kernel |
| The class's check of the level's instances | needed | the comparison finds what it finds, in every test here |
| The class's check of the matcher | needed, and **incomplete**: it finds the instance for lists in scope | the comparison finds what it finds, and the first finding too |
| The class's reading of the source | not trusted | not trusted |

## 6. For the next design round

- **P1. Name the instance in `checkMatcher`.** Give `IsCaseBoolG` and `IsCaseBoolL` the instance `List.L.instNonDet`, in place of the one that Lean finds. That closes the first finding by itself. Where Lean finds that instance today, which is everywhere in the tree, nothing changes. Beside another instance the check would refuse a matcher written with that one, and pass a good one that it refuses today. `V31Tests.matcherPasses` shows it: given the instance, the check accepts the unchanged matcher and refuses the one that runs an alternative twice. Asked on 24 December, Tim left it to the next design round, to be decided together with P2. Until then the gap is open.
- **P2. Put both repairs beside the current checks, and drop nothing.** That closes the third finding, and would close the first without P1. It wouldn't by itself close the second in full, since the class's own check of the matcher would still refuse a good unit after a newer instance. That needs P1 too.

Both change a trusted check. Nothing here retires one, adds a second class or widens the exception.

## 7. Limits

- The tests are finite. Section 4 is proved about the model, and not about every unit in Lean.
- The validator's readers still run in the asking module's scope: `functionArms`, `handedTo` and Lean's own reduction and conversion. I tested instances, macros and coercions, and no changed reducibility or unification hint.
- What an operation in the table means is the unit's matter. The comparison checks that the table's operations are the arm's, and the obligation is about the same table.
- A different spelling of `n + 1`, by a macro, is accepted today and would be refused with the templates. No unit in the tree has one.
- The altered units are hand-written after `List.filter`, but for the lifter's own unit `same` under a newer instance, under the macros of the first and the third finding, and with nothing changed.
- This step has no command that emits declarations, so there is no registration or rollback to test.

## 8. Checks

On Lean 4.36.0, 24 December, at this step's sources on c524fd6a.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 1,926 jobs |
| `lake exe audit` (which `lake test` runs) | passed: 38,111 declarations, no violations |
| `lake exe coverage --repin`, `lake exe coverage` | passed: 613 pin files agree, none of them changed |
| `lake exe inventory --write`, `lake exe inventory` | passed: 858 modules, no excepted edge |
| `scripts/check-{forbidden,trace,guard-order,classical,owner-imports,source-deps,compat}.sh`, `scripts/import-bounds.py` | passed |
| `bash scripts/v31/stale.sh` | the unchanged unit accepted; each of the four changed ones refused by all five validators |

The self-tests of the checks are left to CI. No timing was measured.
