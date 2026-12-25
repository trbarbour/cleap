# Report: step V32 (does a theorem name exactly the unit a client thinks it does?)

24 December 2026 · `doc/TASK-LEAN-PARALLEL-478.md`, V32 · All four items done. Started from the common baseline b3d205366e05fb6bdd29e8cdbfbea76871676dc2. Nothing trusted is changed, and nothing here rests on #487.

**Every answer of production in sections 1 to 8 is the baseline's.** Step V33 ([`REPORT-V33.md`](REPORT-V33.md)) has since repaired the checker. Section 9 says which answers changed. The tests record today's.

**For the four admitted units, yes.** Each theorem's statement is, name for name, the one that a client would write down from the unit's names. This can be read off the statement without elaborating, unfolding or searching for anything.

**The baseline's checker can take a theorem about another unit, and step V33 has closed this.** A macro in the asking module redirects the obligation to `List.filter`, and hides the asked unit's five names in arguments that aren't used. Production then accepts `List.filter`'s theorem for a lifted unit with exchanged arms, for which the kernel would reject it. The inspector answers `unknown` for all five parts. No unit of the tree is affected, and the accepted unit runs as it should: only its evidence is about another. The [review](../REVIEW-LEAN-DURING-478.md) lists this kind of failure in its section 1. This is an independent reproduction on landed code, with a unit that isn't convertible to the other.

**Names aren't enough either.** The inspector says `named` for a unit whose matcher runs a call twice, and for a theorem of a stale module. Section 5 says which claims need more than the statement.

## 1. The four units, and what links each to its theorem

`scripts/v32/units.lean` finds every theorem in the audit's environment that states `V23Rec.Obl` of something, whatever it is called. There are seven: those of the four units; those of `V23Lams.early` and `unused`, whose levels production accepts without the exception; and `V23Rec.obl_of`, the general lemma. Of 96 levels the exception admits four.

`V32Inspect.units` has the names of each unit written out by hand. For `List.filter` (functions in `Cleap.Tests.RegressCore`, evidence in `Cleap.Bridge.V23Fixtures`):

| Part | Name | Where the link to the theorem is read |
| --- | --- | --- |
| Statement | `∀ {α : Type} [inst : NonDet α], Obl …` | The theorem's type |
| Declaration | `List.filter.occObl` | The environment. The link to the unit is a naming convention |
| Type, instance | the statement's two variables | The statement, directly, in each of the five parts that take them |
| Fuel function | `List.filter.L` | The statement, directly |
| Level | `List.filter.G` | The statement, directly |
| Matcher | `List.filter.M1.L` | The statement, directly |
| Table, term | `List.filter.occOps`, `occTerm` | The statement gives the names. What they stand for takes one unfolding each |
| **The matcher's level** | `List.filter.M1.G` | **Not in the statement**, which says only that some such function exists. The lemma `occUnit` names it |
| **The source** | `List.filter` | **Not in the statement.** Only the lifter's record has it |
| Sites 0, 1, 2 | in the term's body | One unfolding, then evaluation |
| The instance for lists | `KicsLean`'s | Inside the definitions of `Obl`'s equations, and not in the statement |

`V23Lams.reject`, `inside` and `redex` are linked in the same way, with functions in `Cleap.Bridge.V23Lams`. `inside` has sites 0 and 1. For these three the lifter's record gives a source called `LogicSkel.…`, a declaration that the surface command makes. So the way back to the function that the user wrote has one more step, which no statement shows.

## 2. The inspector

`V32Spine` reads a type as data: `Type`, constants without universe levels, bound variables and application. Anything else stays as it stands and is never called the same as something. The comparison goes part by part, in order, against a statement built from the client's names.

| Answer | Meaning | Theorem |
| --- | --- | --- |
| `named` | The type is the expected statement, up to the names of its variables and which are implicit | `exact_statement`, `compare_named` |
| | It is given for every such statement | `verdict_self`, `named_of_plain` |
| `different`, with the parts | No meaning of a name that the client doesn't know can make these parts the expected ones | `verdict_different`, `conv_unfold` |
| `unknown`, with the parts | A name that the client doesn't know, or a term outside the fragment. With one meaning of such a name it is the expected one, with another it isn't | `alias_either_way` |
| `malformed` | No theorem that the kernel has taken, or an obligation with another number of parts | tested |

The reading is checked too: `writeStmt_readStmt` says that it loses nothing but names of variables and their marks. The proofs use `propext` and `Quot.sound` at most.

**What is trusted**: that the kernel's environment gives the declaration's own type and kind, that a name's module is the one the environment records, Lean's compiler, and the client's list of names. No reader, elaborator or conversion is.

**`different` is about names.** `verdict_different` holds for every way of converting terms that leaves the known names alone. Lean's own conversion unfolds them, and it takes `List.filter`'s theorem for `redex`. The two units differ in name and in the text of their steps, and not in value.

## 3. The tests

Each row is pinned in `Cleap/Tests/V32Attacks.lean`, the two views and `scripts/v32/stale.sh`. "Kernel" says whether the kernel takes the theorem for the expected statement. "Production" is the trusted step at the baseline; section 9 has the rows that differ today.

| Case | Inspector | Kernel | Production |
| --- | --- | --- | --- |
| The honest statement; other names for its variables, and explicit ones | named | takes it | proved |
| Two units of the tree, evidence swapped (`filter`/`reject`, `reject`/`inside`, `inside`/`redex`) | different, five parts | rejects it | withheld |
| The same, `redex` with `List.filter`'s | different, five parts | **takes it** | withheld |
| Only the level, or level and matcher, of another unit | different, those parts | takes it | withheld |
| Another unit's functions, the right names in unused arguments | unknown, five parts | takes it | withheld |
| A box opened around the fuel function | unknown, that part | takes it | withheld |
| Another instance in one part | unknown, that part | takes it | withheld |
| An innocent alias of the fuel function, or of `Obl` | unknown, that part | takes it | withheld |
| One element type; a second instance, not used | malformed | rejects it | withheld |
| An axiom, a definition, or a theorem that the kernel rejected | malformed | n/a | withheld |
| **A macro on `Obl`, the right names in unused arguments** | **unknown, five parts** | rejects it, or takes it for a twin | **proved** |
| **The same macro in scope, and the honest theorem** | **named** | takes it | **withheld** |
| **One declaration, two importing modules**: nothing in scope | named | takes it | proved |
| the other has an instance for lists that runs as KicsLean's does | **named** | takes it | **withheld** |
| the other has a macro that puts `id` before `Obl` | **named** | takes it | **withheld** |
| **A matcher that runs its first arm twice** | **named** | takes it | **withheld** |
| **A newer instance for lists in the unit's own text** | **named** | takes it | **withheld** |
| Stale import: only a variable renamed in the unit since | named | takes the proof again | proved |
| **Stale import: the unit's arms exchanged since** | **named** | rejects the proof now | **withheld** |

Every part was also changed alone, in four ways: another unit's name, an unknown name, the two variables exchanged, and a term outside the fragment. The answer named that part and no other.

**Looking for names doesn't work.** In the row with the macro all five names are in the statement. `g3Exception` asks whether the statement mentions the level, the fuel function, the term and the table (`getUsedConstants`, `mentionsData`), and the answer is yes. These four questions stop a careless obligation and nothing more. An alias goes the other way: the name isn't there, and the theorem is about the unit.

## 4. Where the two part, and why

1. **The expected statement is elaborated where the question is asked** (`V24Decide.oblType`). So production compares a theorem with what the asking module makes of the text. With a macro there it accepts a statement about another unit and refuses the honest one.
2. **The class's equations are searched for an instance there too**, so an instance that changes nothing costs a good unit its exception.
3. **Production looks at bodies, and the inspector doesn't.** The last three rows in bold are refusals that a statement can't replace. No refusal was dropped or excused in this step.

After the exchange in a stale import, Lean loads the old theorem without a word. Production refuses by reading the unit again, and not by the theorem. Lake would compile the module again, so this takes a build by hand.

## 5. Which claims a statement establishes

"Statement" means the inspector's `named`, with the kernel's environment.

| Claim | Statement | What else it takes |
| --- | --- | --- |
| The theorem is about the constants with these five names, at one type and one instance | **Yes** | |
| They are of the modules that the client expects | **Yes**, with the environment's record | |
| It holds for every element type and every instance of its class | **Yes** | |
| The asking module's instances, macros and notations don't matter | **Yes** | |
| The equations, S1 to S3 and `covers` hold of these functions, as values | **Yes**, if the kernel checked the theorem against the present bodies | A build without stale modules, or the proof checked again |
| The theorem rests on allowed axioms | No | Its proof (`collectAxioms`) |
| Which function is the matcher's level | No | The lemma `occUnit`, or the matcher's body |
| The term is this unit's step | As values only | **Body**: the term's value, and the arm compared as text |
| Which sites the calls have | No | **Reader**: the term's value and the level's arm |
| Each call runs as often as the term says; a matcher runs one arm, once | No | **Occurrences**: every arm as text, with the instance fixed |
| The level hands its calls to this matcher and to no other function | No | **Body**: the level's arm |
| The unit was lifted from the function that the client wrote | No | The lifter's record, and for `@[logic]` the skeleton |

## 6. For the owner of the validator

These are findings for the comparison with V31's final change. Nothing here makes them.

1. **The expected statement needs no elaboration.** `writeStmt m.stmt` is it, built from five names, and it was the type of all four theorems. If production compared with that, neither the asking module nor a template could change which unit the statement is about. The other checks of a unit would stay as they are: this says nothing about runs.
2. **Keep the check of the bodies whatever is done to the statement.** Three rows above have the right names, and a unit that runs otherwise or has changed since.
3. **`mentionsData` and the two questions before it** shouldn't be counted as evidence of which unit it is. The comment on `g3Exception` says that four slips are caught there, which is right for slips.

## 7. Limits

- The fragment has no universe levels. A unit with a level parameter would be `malformed` or `unknown`.
- The client's manifest is trusted. A client who writes the wrong names gets the wrong unit confirmed.
- The inspector compares with one form of statement. It doesn't say of an `unknown` statement whether it is true of the unit; the test's column "kernel" does, by unfolding.
- That `readStmt` and `inspect` run as they are defined rests on Lean's compiler, like every check of this project outside the kernel.

## 8. Checks

On Lean 4.36.0, 24 December, on the baseline with this step's files. Section 9 has the checks after step V33.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 1,934 jobs |
| `lake test` (the audit) | passed: 38,111 declarations, no violations |
| `lake exe coverage` | passed: 613 pin files agree, none of them changed |
| `lake exe inventory --write`, `lake exe inventory` | passed: 862 modules, no excepted edge |
| `scripts/check-{forbidden,classical,guard-order,owner-imports,source-deps,compat,trace}.sh`, `scripts/import-bounds.py`, `scripts/value_readers.py` | passed |
| `lake env lean scripts/v32/units.lean` | four units admitted, all named, as in section 1 |
| `scripts/v32/stale.sh` | 3 rounds as expected, 10 s |

No command is added and no declaration is generated, so there is nothing to test for rollback. The self-tests of the checks are left to CI.

## 9. After step V33

Step V33 makes the obligation from the unit's five names, as section 6 item 1 suggests, and names the instance for lists where the matcher is compared. I ran this step's tests again on its sources. **The inspector's answers are all as they were. Production's changed in four rows of section 3, and now agree with the inspector's in each.**

| Case | Inspector | Production, baseline | Production, now |
| --- | --- | --- | --- |
| A macro on `Obl`, the right names in unused arguments (for the twin, and for the unit with exchanged arms) | unknown, five parts | **proved** | withheld |
| The same macro in scope, and the honest theorem | named | withheld | proved |
| An importing module with an instance for lists that runs as KicsLean's does (all four units) | named | withheld | proved |
| An importing module with a macro that puts `id` before `Obl` (all four units) | named | withheld | proved |

- For the unit with exchanged arms, the theorem is declared at the statement that production elaborated at the baseline, which `V33Before.oblType` keeps. The test also asks what production states today with the macro in scope, and the inspector says `named`.
- **The refusals that rest on bodies stand**: the matcher that runs its first arm twice, the newer instance in the unit's own text, and the stale import with exchanged arms are still `named` by the inspector and withheld by production. So section 5 is unchanged.
- To see the baseline's answers again, run the tests at 67a004c0, this step's first commit.

**Checks**, on main 299a090b with step V33 (PR 524 at 6e4038f6) and this step's files: `lake build --wfail` (1,966 jobs), `lake test` (38,795 declarations, no violations), `lake exe coverage` (617 pin files agree, none of them changed), `lake exe inventory` (878 modules), the scripts listed in section 8, `units.lean` (four units admitted, all named) and `stale.sh` (3 rounds as expected) all passed.
