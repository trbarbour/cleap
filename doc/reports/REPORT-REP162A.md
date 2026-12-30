# Report: step REP162A (seven fields need 6,400 orders)

29 December 2026 · Claude for Timothy Barbour · The final join in `doc/TASK-LEAN-AFTER-1379.md` (PR 1440) · Base `029a36c0a2e183c40aef8a852aeb94cea7a1d15d`, which has steps REP158 to REP162 · Lean 4.36.0 · New module `Cleap/Tests/REP162Bound.lean` · Trace [REP162A](../trace/REP162A.md)

## 1. Answer

**Seven fields need at least 6,400 orders** (`next_bound`). The only assumptions are that there are seven fields and that the orders decide equality. Before, the bound was 6,399 (step REP129).

**The least number is now known to be between 6,400 and 6,427** (`bounds`). The 6,427 orders are step REP142's.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. How the parts fit

| Part | Step |
| --- | --- |
| With 6,399 orders there would be a table for seven fields with three extra lists | REP138B, REP140 |
| Of all kinds of extra lists, two shapes are left | REP141, REP147, REP149 to REP152, REP151B |
| The shape with two absent lists of the same three fields comes down to one arrangement on six fields | REP158 |
| The shape with two absent lists of five fields comes down to 106 arrangements on six fields | REP159 |
| With these 107 excluded, 6,400 follows | REP162 |
| No table for six fields has the one arrangement | REP160 |
| No table for six fields has one of the 106 | REP161 |

Steps REP160 and REP161 define the words of an arrangement on their own, so that they didn't have to wait for steps REP158 and REP159. `same_words` checks that both definitions give the same words for all 107 arrangements, and `same_codes` that the 106 are the same. The rest is an application.

In terms of tables: no table for seven fields has three extra lists (`no_kind`), so any tails that pass for seven fields are at least 1,961 (`tails_bound`).

## 3. Controls

* `other_words`: with one digit changed the words are others, so the comparison isn't true of any two arrangements.
* `wrong_side`: the short arrangement isn't among the 106, so neither exclusion makes the other one superfluous.
* An ordinary table for six fields is kept by step REP162's `real_kept` and step REP160's `real_open`.

## 4. What is left

Whether 6,400 orders are enough is open. The next larger bound, 6,401, needs tables with four extra lists, which no step has classified. The upper bound comes from a search, so a shorter list may exist.

## 5. Checks

`lake build --wfail` for all modules, `lake test`, `lake exe coverage`, `lake exe inventory`, `gen-e3-company.py --check`, `value_readers.py` and the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, all with success.

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
