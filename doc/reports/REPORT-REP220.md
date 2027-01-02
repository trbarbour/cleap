# Report: step REP220 (join the three order rules)

2 January 2027 · Claude for Timothy Barbour · Brief REP220 of the work packages after #1702 (`TASK-LEAN-AFTER-1702.md`, #1763) · Base `6033410b` (`main` with #1786) · Lean 4.36.0 · New test module `Cleap/Tests/REP220Join.lean` · Program `scripts/rep220/join.py` · Trace [REP220](../trace/REP220.md)

## 1. Answer

**The combined test is necessary** (`not_joined`): no table for seven fields lacks four lists with a pattern that it refuses. The test asks for one order for each list that fits all fourteen order rules, for known faces that agree with these orders, with a short list in a line or in a ring, and it uses the shapes of step REP203 and the group of step REP208. No premise is left open. `remains` and `exact` say what is left for seven fields.

**Joining the three new rules gives nothing beyond the rule of step REP205.** The rules of steps REP206 and REP207 exclude no pattern, alone or together. No class passes each new rule by itself and fails them together.

| By program | Alone: excluded patterns, classes | One after the other: patterns left, classes |
| --- | ---: | ---: |
| Start: what step REP197A leaves | | 4,393, 325 |
| REP203, the five shapes | 152, 17 | 4,241, 308 |
| REP205, lists of four and five fields with three common | 196, 13 | 4,045, 295 |
| REP206, lists of four and five with four common | 0, 0 | 4,045, 295 |
| REP207, two lists with the same five fields | 0, 0 | 4,045, 295 |
| REP208, the group | 108, 5 | **3,961, 291** |
| Not in this test: REP214, REP215 and REP217 | | 3,842, 274 |

The class of step REP202 isn't in the start, since step REP197A's program excludes it already. Only REP205's rule and REP208's group overlap, in one class with 24 patterns. Of the 291 classes 24 have no field in all four lists, 42 have one, 110 two and 115 three. The bounds stay at 6,400 to 6,427.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. What is proved, evaluated or estimated

* **Proved in Lean**: `not_joined`, `remains`, `exact`, and that the test refuses **266 patterns in 23 classes** (`refused`). `ledger₁` to `ledger₃` say by which part: 6 patterns by the orders alone, 152 by the shapes and 108 by the group. The shapes and the group have no pattern in common with each other or with the first class (`no_overlap`).
* **Evaluated by program**: the table above. So the other 166 patterns of 432 are not proved excluded. They are in 11 classes, and fall only if the orders are joined with known faces. The theorem covers them as soon as somebody evaluates the test for them. I tried one in the kernel (`[3, 5, 6, 9, 11, 14, 15]`). After seven minutes it had taken 9 GB and was stopped for lack of memory, with another build beside it.
* **Not estimated**: nothing.

## 3. Controls

| Control | Lean |
| --- | --- |
| **An old and a new rule leave a class separately and refuse it together.** It is step REP205's example, the lists `01356`, `02456`, `1256`, `3456` | `apart_both`, `together` |
| With an order of its own for each of its five faces that class would pass, so each list must be the same word in all faces | `one_order` |
| The new rules are the same with both lists read backwards | `both_ways` |
| Two lists with the same five fields can change places, and for 8 of the 14 orders this gives another order | `lists_closed`, `not_same` |
| A short list is tried in a line and in five rings, and a ring does occur in a table for three fields | `line_and_ring`, `free_ring` |
| A pattern that every part lets pass | `passes` |

## 4. What is open

**First unmet obligation**: a kernel check of the 11 classes that need orders and known faces together. The search of step REP202 would have to be cut into parts for each, as that step did for its own class. A smaller certificate for the same search would serve all of them.

Since the rules of steps REP206 and REP207 exclude nothing, a next round could leave them out of programs. They still cut the number of orders that a search has to try.

I propose no change to the library, and there is no decision for Tim.

## 5. Cost and how to reproduce

`REP220Join` takes 107 s and 4.2 GB, and its longest proof by the kernel takes 18 s. The second kernel isn't installed here, so I haven't timed it.

```sh
lake build Cleap.Tests.REP220Join                 # with steps REP205 to REP208, more than an hour
lake env lean scripts/rep186/tables.lean | python3 scripts/rep220/join.py     # a minute, four processes
```

Nothing in Lean relies on the program. It reads the lists of the three new rules from the Lean files of steps REP205 to REP207. The module is registered as an example, by its own entry file. No library module, command, setting or CI file changed.
