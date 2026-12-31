# Report: step REP185A (no empty list with three absent ones)

30 December 2026 · Claude for Timothy Barbour · Brief REP185 in `doc/TASK-LEAN-AFTER-1508.md` (PR 1570) · Second part of step [REP185](REPORT-REP185.md) · Base `aab2fa63de46bfe405616e96be2ec6dfc4028c93` (#1612) · Lean 4.36.0 · Modules `Cleap/Bridge/REP185A{Table,States,Route}.lean` · Tests `Cleap/Tests/REP185A*.lean`, result in `REP185ANone.lean` · Trace [REP185A](../trace/REP185A.md)

## 1. Answer

Step REP175A leaves three cases for 1,961 tails and seven fields. **The second one, with the empty list and three absent ones as extra lists, can't happen** (`none_left`). This holds for fields of any type and for every order of the fields in the lists. The first part left 30 classes; all of them are excluded here.

So two cases are left (`remains`): four absent lists, or no four words that give the spare ones. **The bounds stay at 6,400 and 6,427** until these are excluded too.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The argument

A table is followed from what is known about its tails. At first these are the seven tails with one field.

1. **Faces.** Choose some fields such that each absent list has another one. The tails with these fields only, without the empty one, are a bijective table for them. A search of step REP72's kind finds all such tables, so the given table has the tails of one of them (`Is.facet`). Two faces that overlap have to agree, because the tails found first are known in the next search.
2. **Names.** What is known is compared up to other names for the fields and up to reversing all tails (`Is.move`, `Is.keeps`). So 190 states are enough.
3. **Searches.** Leave out one field. The lists without it are the open ones of a table for six fields, and some tails are known. Step REP151B's search shows that there is no such table, for any order of the fields in the open lists (`closed`). There are 163 searches with 54,132 steps, the longest with 4,424.

**With a field common to all three lists** (29 classes) the other six have a bijective table. Step REP111 gives its arrangement of the triples (`arranged`). The kernel finds that only one table for six fields has it, up to names and reversal (`first_way`). It has 326 tails, and all 29 classes continue from there. A second and a third common field give 5 more states, with 587 and 799 known tails.

**Without one** (one class: each list has two fields and no field is in two lists) there are faces with three fields, one from each list. Their tables are determined by one middle field each, and the ways split by these.

`route` follows the ways for a pattern, and `covered_*` does so for all 4,096 orders of the classes. It has numbers for the patterns, so the kernel meets the same ones again and does each once. That takes about a tenth of a second at most for each pattern, instead of a whole second with lists.

## 3. Checks and controls

* **`needs`**: a search doesn't end without the last number of its certificate, without its known tails, or with another open list.
* **`needs_kids`**: a step isn't accepted without a state for each table, or with an empty certificate.
* **`others`**: two patterns outside the classes, whose ways don't end.
* **`four`**: step REP185's table for four fields is one of the tables meant here. So the notion isn't empty.
* **Counts.** The 30 classes are those of step REP185's `classes`. `in_classes` checks that each of its 87 patterns is in one of them for some order of the lists and fields. These are patterns and no counts of ordered lists; the orders inside the lists are left to the searches.
* `scripts/rep185a/certificates.py` writes the certificates, with `scripts/rep151b/search.rs` and `scripts/rep185a/tables.rs`. Nothing relies on them. It takes about four minutes on four cores.

## 4. For the join

`remains` has the same premises as `REP175A.remains` and drops the case of the empty list. **First unmet obligation**: the case of four absent lists (REP186, and REP180 to REP184 for repeated ones), and the one without four words that give the spare ones.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail Cleap.Tests.REP185ANone`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build and the self-tests are left to CI.

The kernel takes about 13 minutes of processor time for all test modules, in seven parallel modules. Each single proof takes about 20 seconds, and a few take up to 30 when four run at once, so that a second checker that keeps what it evaluates doesn't need much memory.

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
