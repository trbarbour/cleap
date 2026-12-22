# Report: step V24 (the readers behind the exception for `List.filter`, and the exception)

22 December 2026 · `doc/TASK-V24.md` · Parts V24.2 and V24.3 done. V24.1 and V24.4 change `Cleap/Meta/PairTarget.lean` and have pull requests of their own.

## 1. Uses matched one to one (V24.2)

The lifter's record and step V22's reading are now made into lists of one type, and compared as multisets of (scope, path, function): `V22CallRead.compareUses`. `P22Tests` (`#calls_agree`) and step V23's W11 both use it. It replaces a lookup by path, which could use one reading for two records, and W11's comparison of paths alone.

- **H1.** `agree_iff`: the comparison holds exactly when each use is recorded as often as it is read. Axioms: `propext`, `Quot.sound`.
- **Scope.** The reader now numbers the lifted lambdas of a body in the validator's order, and names the scope of each site. A supply that isn't built from a scope's own is refused.
- **One name for a function.** Before, the comparison asked for each site whether the two accounts *could* mean one function. Now both are written in one form first: the call that returned it, a parameter, or a lifted lambda, and how many of its arrows are consumed. A function that both can't name never agrees. The arrow of a call's own function is compared now, and wasn't before.
- **An alternative that is a lifted lambda** was read as the matcher's own binder, so that a function made in it counted as made once. It is read as a value now.

**T3** (`Cleap/Bridge/V23Calls.lean`). Both of the brief's examples are refused. On real programs, each of these changes to the record is found: a use left out, a use written twice, the functions of two sites exchanged in one scope or between two, and one function given to both. The lifter numbers the sites of a unit through its lambdas, so no lifted body has one path in two scopes. A body written by hand has (`onePath`): there the comparison without scopes accepts an exchange, and the one with scopes refuses it.

**The counts are the same** (acceptance 2). Over all modules, 33 bodies hand 69 sites to functions that calls returned, before and after. The new test unit `inLams` adds one body with 2 sites, so `#calls_agree` prints 34 and 71 there.

## 2. The decision apart from its tests (V24.3)

`Cleap/Bridge/V24Decide.lean` holds the decision (`decideUnit`, `noException?`). Neither it nor anything it imports is a test, a fixture or a command that prints on a unit.

| Moved | From | To |
| --- | --- | --- |
| The decision | `V23Class` | `V24Decide`; the commands stay |
| What the commands share: closed terms, generated data, the test of a theorem as evidence | `V20G3Class` | `Cleap/Bridge/V24Evidence.lean` |
| `#occurrences` | `V21Read` | `V20G3Class`, with the other commands |
| The lift of `List` | `Cleap/Tests/Basic.lean` | `Cleap/Bridge/V24List.lean`, which `Basic` imports |

The last was the only test that the decision needed: `List.L` was derived there. That edit of `Cleap/Tests/Basic.lean` is outside the brief's list of files, and S6 can't be met without it. The new home is not the library: step E3 kept `List` out of it until a library module uses it. No statement, message or generated name changed.

**T4.** The import check goes into the list of prohibitions that step I14 introduces (its E3), once that is in.

## 3. For a rule for recursion over a list

What such a rule can take from this class, and what it lacks:

- **There:** the step as a typed term, checked against the code; each recursive call with its site and its path; distinct calls at disjoint supplies over the whole recursion (`V23Rec.Made.disjoint`); and the recursion's value depending on the predicate only at the runs made (`covers`).
- **Missing:** a model of recursion over a list, as `recLS` is for numbers, with the list's holes and its fuel; the equation between the lift and that model; the step's monotonicity in the recursive result; and a source reading of a list recursion. The class never matches or applies an element. A rule that does needs a premise on the elements.
- **Narrower than it looks:** the class fixes the predicate before the list, one element type for the list and the result, and one supply. `List.map` has two element types, and its supply is two places further on.
