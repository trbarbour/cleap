# Report: step V22 (a returned function identified by its call; the obligation through a nested selection)

22 December 2026 · doc/TASK-V22.md · V22.1 to V22.4 done. Comparison mode: production is unchanged and still refuses `List.zipWith` and `List.filter` (W7).

## Findings

1. **`List.zipWith` meets what refusal G3 protects.** `#logic_nested_class` generates `List.zipWith.nestedObl`: on one path each supply is given to one occurrence, independent calls have disjoint supplies over the whole recursion, and the recursion depends on the head's function only at the calls listed. The kernel checks this on the occurrences read before inlining, and the reading is trusted, as in V21.
2. **The lifter's record can't tell two calls of one callee apart, and neither can the validator.** Both name a returned function by its callee. The lifter was outside this step's files, so the call's identity is computed by a second reader beside the validator and compared with it. No unsoundness was found: the validator checks supplies, and doesn't compose summaries through a returned function. Proposal P1 is to record the call.
3. **A closure made by a call is written at one place, and is a new function at each call.** So a static place alone doesn't identify it, and neither does the call alone when the callee returns its argument. The rule that serves both is the place where the value was *made*, with the invocation it was made in. The call enters only when the callee makes the value.
4. **Adequacy no longer needs the class's digits.** In V21 the data had to be tied to V20's digits and contexts. Here it follows from the data directly: a term's meaning depends on the calls' results only at the calls it makes (`den_congr`). The same argument would serve `List.filter`.

## 1. What W2 needed beyond `ListCase`

`ListCase` says which continuation the inner matcher runs on a path, and on which fields. Four things were missing:

- **The second list travels.** The recursive call takes the selected tail, so the judgement on the recursion (`Reached`) carries the second list, and each step has its own.
- **A path has two sources at each step:** the outer list's decisions, then the inner list's, then those of the recursive call.
- **A call that takes two supplies.** Each arrow's supply is an entry with its own address, so "one occurrence for each supply" also says that the head's two arrows get two supplies.
- **Results of two types**, the head's element and the recursion's list. A meaning is a pair of the two (`Two`), and a term uses one side.

Two alternatives are never on one path by `SelectsL.unique` (`Runs.same`), so the two arms may use one supply (`alternatives_once`). Two calls in one arm are always on one path (`twoRecs_fails`).

## 2. Theorems

| # | Statement | Where | Axioms |
| --- | --- | --- | --- |
| H1 | `onePer_of_linear`, `Executed.disjoint`, `zip_adequate`; together `ZipObl`, from `zipObl_of` | `Cleap/Bridge/V22Zip.lean` | `propext`, `Quot.sound` |
| H1 for `List.zipWith` | `List.zipWith.nestedObl`, generated | `Cleap/Bridge/V22Fixtures.lean` | `propext`, `Quot.sound` |
| H2 | `inst_forward`: a site handed to arrow `j` of a call that forwards its parameter after `i` arrows instantiates by arrow `i + j` of what that call was given, through any chain. `inst_two_calls`: two calls of one callee instantiate by their own arguments, and are one function exactly when the arguments are | `Cleap/Bridge/V22Calls.lean` | `propext` |
| W1 | `eval_forward`, `same_argument`, `fresh_ne`; `one_origin`: two calls return one function only if one of them was given it | `V22Calls.lean` | `propext`, `Quot.sound` at most |
| W3 | `zip_nil`, `zip_cons` | `V22Zip.lean` | `propext`, `Quot.sound` at most |

## 3. Tests (`Cleap/Bridge/V22Tests.lean`, `V22Fixtures.lean`)

| Id | Result |
| --- | --- |
| T1 | Two calls returning one argument: one identity. Given two arguments: two. One call's result used twice: one. Two calls that make closures: two, told apart by the call. An under-applied call with its captured argument, returned by two calls: one. Also through a chain, and `Boundaries.sharedForward` and `separateForward`, with the arrow consumed. The answers agree: two when one result is used twice, four for two calls |
| T2 | An empty first list and a failing second: the empty list, since the compiled match doesn't inspect the second there. A first list that isn't empty and a failing second: failure. An empty second list and a head's function that fails: the empty list, and the judgement lists no call. Proved for every fuel, supply and function, and run on numbers. A shared choice in both lists: 6 answers, and 10 when the choice is made twice |
| T3 | `swapped`: refused by the validator against `List.zipWith`'s record, by the kernel (`swapped_not_zipWith`) and by the comparison. Its own calls are apart, so it isn't refused for a shared supply |
| other mutants | One supply for both arrows, for an arrow and the recursion, for two recursive calls, or for two runs of a delayed call: the check fails. One call bound and read twice: accepted. The recursion on the whole second list, a call where the second list is empty, the head's function held after one arrow, a second run in the guard arm, in the matcher or in the fuel level: refused by the reader |
| T4 | As read: proved. Another table with the same meaning: proved, and reported. A table with another meaning: the kernel refuses the erasure (`doc/BOUNDARY-G3.md`, section 4) |
| command | Records 4 declarations. An injected failure after the work, or after the first declaration, leaves nothing, and a retry succeeds. `List.filter` is refused and leaves nothing |
| T5 | Section 5 |

## 4. Decisions and readings

- **`PairTarget.lean`, `V20G3Class.lean` and the V21 modules are unchanged.** The brief allows editing them. A separate reader, compared with the validator's occurrences, gives the identity without a change near the root, and leaves no conflict with TASK-A7.
- **What the identity reader doesn't name:** a function bound by a pattern or returned by a match, what a recursive unit returns, and a value made inside a lambda. A lambda's runs are invocations that this data doesn't tell apart. It says "unknown" for these and names nothing wrongly.
- **A choice between functions is one function,** made where the choice is written: its identifier is drawn once.
- **A second command, and not a wider `#logic_g3_class`.** The two classes share the validator's verdict, the exactness check and the evidence check. The data differ. A common representation is the note's subject.
- **The matcher's evidence** is `List.zipWith.M1.listCase`, which `#logic_matcher_class` generates. The command requires it, and reads the matcher's equations as written again.
- **Paths** are sequences of alternatives. With one choice in both lists the judgement also covers paths that take two alternatives of it. The obligation holds there too, so this asks for more and never less (`V22Tests`, T2).
- **Bodies in the class** make no call where the second list is empty. A `zipLongest` would. Its class needs the recursion on an empty second list, and is left out.

## 5. Census (T5)

From `Audit/pins/records/`, `main` at `edd2eb9` and this branch:

| | validated | failed | no record |
| --- | ---: | ---: | ---: |
| `main` (`edd2eb9`) | 677 | 6 | 6 |
| this branch | 687 | 6 | 6 |

The ten additions are the ten programs of `Cleap/Bridge/V22Lams.lean`, new in this step. No line that was there changed. The wrong lifts of `V22Twin` are written by hand and have no record, so they aren't in the census.

On this branch, 28 recorded bodies apply a function that a call returned. The identity reader names the call for every one, and its list of uses agrees with the validator's on each.

## 6. The note, and its questions for Tim

`doc/NOTE-G3-LIFTER.md` proposes that the lifter write the occurrences as a typed term before any reduction, and that the unit be generated from it, with the present reader as the second opinion. Its section 7 has five questions with recommendations: how the unit is generated, what a difference between the two readings refuses, whether `List.zipWith` comes in the same step, whether the record names calls, and when the change near the root lands.

## 7. Proposals

- **P1.** Record the call in `FnBaseRec.ret` when the lifter is next changed (the note's Q4). Then the validator compares it, and the reader of step V22.1 becomes the second opinion.
- **P2.** Prove `List.filter`'s adequacy from its data as here, when the common representation is written. Then V20's digits and contexts are no longer premises.
