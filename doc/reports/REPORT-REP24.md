# Report: step REP24 (how many search occurrences does a total valuation represent?)

25 December 2026 · Claude for Timothy Barbour · Brief [REP24](../TASK-LEAN-AFTER-554.md) · Base `699aec04` · Lean 4.36.0 · New modules `Cleap/Bridge/REP24Regions.lean`, `REP24Count.lean` · Tests `Cleap/Tests/REP24Worlds.lean` · Trace [REP24](../trace/REP24.md)

## 1. Answer

**One, or none.** A total valuation belongs to at most one path of a round of the search. In the other direction, one path stands for as many valuations as there are ways to fill in the choices that it didn't demand.

```text
number of assignments with the value v  =  Σ over the answers with the value v of  share(answer)
share(answer)  =  product of the alternatives of the choices that the answer didn't demand
```

This is `searchAt_count`, about the runtime's `searchAt`. The left side is the library's meaning `sem` and doesn't mention a search.

So there are three counts, and none decides another:

| Count | Example `x and y`, `y` read only if `x` is true |
| --- | --- |
| assignments (total valuations of `x` and `y`) | 4 |
| occurrences (answers of the search) | 3 |
| different values | 2 |

* **values ≤ occurrences ≤ assignments** (`values_le`, `occurrences_le`). The last two agree exactly when every answer has demanded every choice that has more than one alternative (`occurrences_eq_iff`, `share_eq_one_iff`).
* **The number of occurrences isn't a function of the meaning.** `x and y` written so that it always reads both has the same value under each assignment and four occurrences instead of three (`not_the_meaning`). Occurrences count what the program asked for, as C5 and C6 said (D24). Assignments don't.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. The statements

A **world** is a finite list of choices, each once, with its number of alternatives. `Total W` has one alternative for each; one that doesn't exist can't be written. A program is **choice-only** in `W` if its search asks only for choices of `W`, always with that number of alternatives, and posts no guard. `closedB` computes this for a finite tree.

**Every program** (the premise `OpenSteps` is a law of the result type, from step C5):

* **Paths fork** (`round_forks`). Any two paths of a round, finished or waiting, made the same demands with the same alternatives up to one point. There both demanded the same choice and got different alternatives. This is stronger than C5's `Differ`: it says where in the ordered trace they part.
* So their regions are disjoint, and a valuation satisfies at most one map of a round (`at_most_one`). Two derivations that share a valuation are one (`same_occurrence`).

**Every good program, with unknowns and guards too** (`placed`): a coherent valuation under which the program has the value `v` satisfies the map of an answer whose instance is `v`, or a map that still waits. It is never filed under a failure or a cut.

**Choice-only programs:**

* **Each assignment has exactly one place** (`one_place`): an answer, a failure, a cut by fuel or a waiting path. So the four sums of shares add up to the size of the world at any fuel and any budget (`shares_sum`).
* **One visit of the runtime keeps the sum** (`visit_share`): `KicsLean.visit` replaces a node by children whose shares add up to its own.
* **While paths wait** (`count_bounds`), the shares of the answers with the value `v` are a lower bound for the assignments with that value. Adding the waiting shares gives an upper bound.

The runtime's result keeps answers and flags only. `round` is the same search with a full account, and `searchAt_round` proves that it has the same answers in the same order, and that the two flags say whether its lists of cuts and of waiting paths are nonempty.

## 3. The rows

`rows` runs the search. `assignments` gets the first numbers from the theorem. `apart` computes the same numbers from the meaning, without a search.

| Case | assignments / occurrences with `true` | with `false` | values |
| --- | --- | --- | --- |
| An ignored choice, then `true` | 2 / 1 | 0 / 0 | 1 |
| One choice read twice | 1 / 1 | 1 / 1 | 2 |
| `true <\|> true` | 2 / 2 | 0 / 0 | 1 |
| `x and y`, lazy | 1 / 1 | 3 / 2 | 2 |
| `x and y`, both read | 1 / 1 | 3 / 3 | 2 |
| Fails if `x` is false, else `y` | 1 / 1 | 1 / 1 | 2 |

Where the four assignments are (`ledger`):

| Case | answers | failures | cuts | waiting |
| --- | --- | --- | --- | --- |
| Failure, enough nodes | 2 | 2 | 0 | 0 |
| Fuel needed on one side, fuel 1 | 2 | 0 | 2 | 0 |
| the same, fuel 4 | 4 | 0 | 0 | 0 |
| Lazy `x and y`, 1 node | 0 | 0 | 0 | 4 |
| the same, 3 nodes | 2 | 0 | 0 | 2 |
| the same, 5 nodes | 4 | 0 | 0 | 0 |

A cut by fuel makes the count right for that fuel and too low for the query (`fuel`: 1 at fuel 1, 3 at fuel 4).

## 4. What the premises are for

| Premise | Without it | Test |
| --- | --- | --- |
| **Fresh IDs** | Two source choices with one ID: the count is right for the target and wrong for the source. "`x` differs from `y`" has two assignments, and none with a shared ID. That the generator's IDs are fresh isn't proved here | `one_id_for_two` |
| **The choice is recorded** | This is the tag that the brief asks about. `true <\|> true` without the entry of its choice has two occurrences with the same, empty map, so the regions coincide. No further tag is needed while every alternative is recorded | `without_the_tag` |
| **One number of alternatives for each ID** | An ID with two alternatives on one path and three on another: no world fits, and there are five occurrences where a world with two alternatives has four assignments. The paths still fork | `uneven_counts` |
| **Ground answers** | An unknown bit as the result is one occurrence with two values, so "values ≤ occurrences" fails | `open_answer` |
| **A lawful probe** (`OpenSteps`) | A type whose probe forgets a decision reports one map twice | `t3_twice` in `Cleap/Tests/CountDerivations.lean` (C5) |

Determinism isn't a separate premise: a probe is a function of the map.

## 5. What isn't proved

* **Counts with guards or unknowns that carry arguments.** `placed` and `at_most_one` cover them, but the product formula doesn't. A guard removes valuations that no path then stands for, and a number has infinitely many.
* **`needsFuel` is written by hand**, with the cut that a lifted recursion makes. The other queries in the rows come from `@[logic]`.
* **The world is supplied.** Its adequacy for one program is computed by `closedB`. No theorem builds the world from a source.
* **Counts over several rounds.** `searchAt` is one round. For the search over rounds, C5's `search_enumerates` gives the same answers, but the shares aren't restated for it.
* **Cost.** Nothing here was timed, and no search was changed.

## 6. Beside REP23 and CA15B

The comparison was made after the proofs, and nothing is imported. REP23 (finished, not yet in `main`) relates two residual pairs, and its `count_tells` shows that counting valuations sees an unused private bit where the joint relation doesn't. That is this step's `share`: the unused bit doubles it. REP23's observation is the set of values, which corresponds to the third count here. CA15B asks the Agda twin of this question and had no result to compare with. Its example `if x then y else False` with four rows, three successes and two values is the row "lazy" above, with the same three numbers.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py`, `value_readers.py`, and the self-tests `scripts/test-checks.sh a`, `b` and `c`. Group `d` is left to CI. The first coverage run asked for the two pin files below; after `lake exe coverage --repin` it passes.

```text
lake build Cleap.Tests.REP24Worlds
```

**Shared files changed, all by additions:** `Audit/Library.lean` (two modules), one import each in `CleapTests.lean` and `Cleap/Bridge/E9Tests.lean`, and the generated lists `Audit/InventoryExamples.lean`, `Cleap/Bridge/AuditAllImports.lean`, `E3CompanyV5.lean` and `E3CompanyV7.lean`. The test queries are generated, so the step adds two pin files, `Audit/pins/{generated,records}/Cleap.Tests.REP24Worlds.pin`. No existing pin changes. No production, CI, command or policy change.
