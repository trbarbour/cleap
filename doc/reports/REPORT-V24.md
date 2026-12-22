# Report: step V24 (the readers behind the exception for `List.filter`, and the exception)

22 December 2026 · `doc/TASK-V24.md` · All four parts done.

## 1. The supply's place (V24.1)

Production's check of the supplies finds the supply of a recursive call by the type of the level's binders (`PairGen.supplyPlace`), written as `Supply`, and not as the third argument. No such binder: a rigid unit, with nothing to compare. Two, a path that isn't written `Supply`, or fewer binders written than the type has: refused, with the reason.

- **T1** (`Cleap/Bridge/V24Supply.lean`), each level handed to production's own check: accepted with two sites and with none, also with a type parameter in front; refused with one site twice, a computed site, two supplies, and a supply that can't be recognised.
- **T2.** A reader that reduces the binder's type first is wrong on all seven levels to refuse. The third argument is wrong on four.
- **One pinned verdict changed** (acceptance 1): `V23Tests.sameSite`, which has two calls at one site and was accepted.
- Step V23's comparison read the arguments itself. It uses production's reader now.

## 2. Uses matched one to one (V24.2)

The lifter's record and step V22's reading are now made into lists of one type, and compared as multisets of (scope, path, function): `V22CallRead.compareUses`. `P22Tests` (`#calls_agree`) and step V23's W11 both use it. It replaces a lookup by path, which could use one reading for two records, and W11's comparison of paths alone.

- **H1.** `agree_iff`: the comparison holds exactly when each use is recorded as often as it is read. Axioms: `propext`, `Quot.sound`.
- **Scope.** The reader now numbers the lifted lambdas of a body in the validator's order, and names the scope of each site. A supply that isn't built from a scope's own is refused.
- **One name for a function.** Before, the comparison asked for each site whether the two accounts *could* mean one function. Now both are written in one form first: the call that returned it, a parameter, or a lifted lambda, and how many of its arrows are consumed. A function that both can't name never agrees. The arrow of a call's own function is compared now, and wasn't before.
- **An alternative that is a lifted lambda** was read as the matcher's own binder, so that a function made in it counted as made once. It is read as a value now.

**T3** (`Cleap/Bridge/V23Calls.lean`). Both of the brief's examples are refused. On real programs, each of these changes to the record is found: a use left out, a use written twice, the functions of two sites exchanged in one scope or between two, and one function given to both. The lifter numbers the sites of a unit through its lambdas, so no lifted body has one path in two scopes. A body written by hand has (`onePath`): there the comparison without scopes accepts an exchange, and the one with scopes refuses it.

**The counts are the same** (acceptance 2). Over all modules, 33 bodies hand 69 sites to functions that calls returned, before and after. The new test unit `inLams` adds one body with 2 sites, so `#calls_agree` prints 34 and 71 there.

## 3. The decision apart from its tests (V24.3)

`Cleap/Bridge/V24Decide.lean` holds the decision (`decideUnit`, `noException?`). Neither it nor anything it imports is a test, a fixture or a command that prints on a unit.

| Moved | From | To |
| --- | --- | --- |
| The decision | `V23Class` | `V24Decide`; the commands stay |
| What the commands share: closed terms, generated data, the test of a theorem as evidence | `V20G3Class` | `Cleap/Bridge/V24Evidence.lean` |
| `#occurrences` | `V21Read` | `V20G3Class`, with the other commands |
| The lift of `List` | `Cleap/Tests/Basic.lean` | `Cleap/Bridge/V24List.lean`, which `Basic` imports |

The last was the only test that the decision needed: `List.L` was derived there. That edit of `Cleap/Tests/Basic.lean` is outside the brief's list of files, and S6 can't be met without it. The new home is not the library: step E3 kept `List` out of it until a library module uses it. No statement, message or generated name changed.

**T4.** `scripts/import-bounds.txt` (step I14, E3) prohibits the checker from depending on `Cleap/Tests/Basic.lean`, step V20's fixtures, step V23's units, and the modules of commands. With the old import put back in `V20Filter`, the check fails and prints the path.

## 4. The exception (V24.4)

Before production refuses by G3, it asks a checker, if one is installed (`PairGen.g3CheckerHook`). `Cleap/Bridge/V24Checker.lean` installs one when it is imported: `noException?`, which runs `decideUnit` again on the unit as it is and requires `u.occObl` to be a registered theorem of the obligation on that unit's own term and table. Where it holds, G3's two answers are withdrawn: a call in a position that isn't allowed, and two calls at one site. Every other check still runs. A second checker is an error.

**T5** (`Cleap/Bridge/V24Exception.lean`).

- **Granted:** `List.filter` and three more units of its class.
- **Refused, with the reason why the exception is withheld:** an arm that can't be read; another table under the unit's name; another unit's evidence; no evidence; a level that is no lifted unit; a checker that fails. Without a checker, the refusal reads as before.
- **Another check still refuses:** a level that fails G3 and has a computed site is refused for the site, even by a checker that grants everything. `List.filter` itself passes G3, and the rule for a recursion refuses its shape, as before.

**The comparisons of steps V18, V20 and V22 don't use the exception** (`PairGen.withoutG3Exception`). They ask what the checks say by themselves, and the exception rests on their answers. So no pin of theirs changed. That takes one line in `Cleap/Bridge/V18Tests.lean`, which the brief doesn't list.

**What it changes today: no client program.** No library module imports the checker, and the shape of a recursion over a list is refused in any case.

**What is trusted.** The checker is code that production calls: a wrong checker could grant an exception. It is one procedure, and its answer rests on a theorem that the kernel checked, on the unit's arm written again from the term and compared with production's, and on the reading of that arm. `doc/BOUNDARY-G3.md` lists the rest.

Not done: the comment in `Cleap/Std/Bool.lean` still says that the lift of `List` is in `Cleap/Tests/Basic.lean`. A comment there rebuilds most of the tree, so it can go with the next change to that file.

## 5. For a rule for recursion over a list

What such a rule can take from this class, and what it lacks:

- **There:** the step as a typed term, checked against the code; each recursive call with its site and its path; distinct calls at disjoint supplies over the whole recursion (`V23Rec.Made.disjoint`); and the recursion's value depending on the predicate only at the runs made (`covers`).
- **Missing:** a model of recursion over a list, as `recLS` is for numbers, with the list's holes and its fuel; the equation between the lift and that model; the step's monotonicity in the recursive result; and a source reading of a list recursion. The class never matches or applies an element. A rule that does needs a premise on the elements.
- **Narrower than it looks:** the class fixes the predicate before the list, one element type for the list and the result, and one supply. `List.map` has two element types, and its supply is two places further on.
