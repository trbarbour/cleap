# Report: step REP61 (the structure of a table in which each tail does its own work)

26 December 2026 · Claude for Timothy Barbour · Brief [REP61](../TASK-LEAN-AFTER-811.md) · Base `01be3ec8` (`main` with #863) · Lean 4.36.0 · New module `Cleap/Bridge/REP61Tight.lean` · Tests `Cleap/Tests/REP61Six.lean` · Trace [REP61](../trace/REP61.md)

## 1. Answer

**The structure is as the brief says, for any number of fields, if the table has the empty tail.** The brief doesn't state that condition. Without it the claims are false (section 4).

A *table* is a list of tails, each a list of fields without repetitions. It is **tight** (`Tight`) if

* it has the empty tail, and no tail twice, and
* for each field `m`: if `m` is erased from every tail, the result has each list over the other fields exactly once.

With two fields or more these are the tables of the least size that meet REP46's condition (`tight_iff`). So REP53's property is an exact description, not only a consequence.

For every tight table:

1. **Restriction** (`Tight.keep`). The tails over some of the fields are a tight table for these.
2. **No field alone** (`Tight.no_single`), and **exactly one order of each pair** (`Tight.one_way`).
3. **No cycle** (`Tight.trans`): with `ab` and `bc` it has `ac`. The reason is the tail of three fields: it must be `cba` (`Tight.three`).
4. **Normal form** (`normalize`). `arrange` sorts the fields by the pairs. `rename` takes that order to any listing one likes, `unname` is its inverse, and the renamed table is tight with all pairs along the listing. The order of a table is unique (`Tight.runs_unique`).

**Axioms.** `propext` and `Quot.sound` at most, pinned for nine theorems.

## 2. What it gives: one table is enough

A family of orders needs tails for each choice of the fields that were asked for first. REP46 and REP53 had one table for each number of fields that are left. By restriction **one tight table for all fields holds all the others** (`oneTable_meets`), and the family has the least size that REP46's condition allows (`oneTable_length`). Only a field that is left alone needs a test of its own.

`one_table_iff` is a client of this. The 326 tails of REP53 alone give 1,099 orders that decide every client, for any six bits in any nesting. The table for five fields isn't used: 65 of the 326 tails do its work.

It also helps to rule tables out. If there is no tight table for seven fields, there is none for more (`none_above`). Whether there is one for seven is REP62's question, and nothing here says so.

## 3. Why

**Restriction.** Take a list `u` over the smaller part, without `m`. The tail that becomes `u` when `m` is erased has only `m` and the fields of `u`, so it is over that part.

**Leaving tails out isn't erasing a field.** If `f` is erased from the 326 tails, one gets all 326 lists over the other five. That is never a tight table, if two other fields are left, since it has a field alone (`Tight.erased`). Leaving out the tails that have `f` gives 65.

**Pairs.** Some tail becomes `a` when `b` is erased. It is `a`, `ab` or `ba`. The first is excluded, since it does the same work as the empty tail when `a` is erased. The other two do the same work when `a` is erased, so only one is there.

**Three fields.** Let `ab` and `bc` be there. Some tail becomes `cb` when `a` is erased. It isn't `cb`, since `bc` is there. It is neither `acb` nor `cab`, since each of them becomes `ab` without `c`, and `ab` is there. So it is `cba`. Without `b` that is `ca`, so `ca` isn't there, and `ac` is.

## 4. First obstruction: the empty tail

For two fields the tails `a` and `b` have the property that the brief starts from: without `a`, and without `b`, each list comes out once. The table has fields alone and no pair (`empty_needed`). REP46's condition asks for the empty tail, so REP53's tables have it. The definition here says so.

**One field.** The brief asks for at least two letters. Restriction itself holds for one field too: the tails over it are the empty tail only, and that is tight. But REP46's condition fails there, since no tail tests the field (`one_field`). So `tight_iff` and `keep_passes` need two fields, and `Tight.keep` doesn't.

## 5. Examples and controls

* **REP46's table for four fields isn't in normal form** (`four_order`). Its order is `c, b, d, a`. The renaming `a→d, b→b, c→a, d→c` makes it normal, and the way back gives the same table (`four_normal`). No other order fits (`four_unique`). REP53's table is normal already (`six_runs`).
* **A cycle of three pairs**: excluded for every table (`no_cycle`). Computed for three fields: no fifth tail completes `ab, bc, ca`, and `cba` completes `ab, bc, ac` (`cycle_fails`).
* **Wrong tables** (`wrong`): a field twice in a tail, both orders of a pair, a tail twice, a tail too many. **A wrong listing**: `a, b, c, d` for REP46's table (`four_order`).
* **Two pairs of programs** with six fields, one that agrees and one that doesn't, by the 1,099 orders of the one table (`pairs`).
* **Without Lean:** `scripts/rep61/tight.py` lists all tight tables for two, three and four letters and checks every claim for each. This is a finite check.

| Letters | Tight tables | In normal form | Tables like in section 4, without the empty word |
| --- | --- | --- | --- |
| 2 | 2 | 1 | 1 |
| 3 | 6 | 1 | 3 |
| 4 | 72 | 3 | 42 |

Each normal form belongs to one table for each order of the letters, as the uniqueness says.

## 6. Recommendation

* REP62 and REP63 may assume the normal form without loss of generality, once this is in `main`.
* `Tight` is a better starting point than `Passes` with a bound on the length, wherever least tables are studied.
* No change to a procedure, command or default is proposed.

## 7. What is left

* **How many tight tables there are**, and whether there are any for seven fields. This step enumerates nothing in Lean.
* **Tails with four fields or more** aren't determined by the order. For four fields there are three normal forms.
* **Whether other families decide** isn't touched. The theorem about clients uses REP46's condition as sufficient only. REP54's converse isn't used.
* **Trust.** As in REP29 to REP53: the theorems are about C6's source language and its translation, not about CLeaP's generator (REPORT-C6).

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI. The bridge module builds in about a second and the tests in ten.

```text
lake build Cleap.Tests.REP61Six
python3 scripts/rep61/tight.py
```

**Shared files changed:** none. The two modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
