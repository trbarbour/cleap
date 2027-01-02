# Report: step REP213 (a short absent list, and few common fields)

2 January 2027 · Claude for Timothy Barbour · "REP213 — Cover the short corner" in `doc/TASK-LEAN-AFTER-1702.md` (PR 1763) · Base `06c2d5130e29a49343aadf04917ea93ab2b362cc` (#1765) · Lean 4.36.0 · `Cleap/Tests/REP213Corner.lean` · Trace [REP213](../trace/REP213.md)

## 1. Answer

**The [note's](../NOTE-LEAN-1702-EIGHT.md) eight classes A to H are all there is in the short corner.** `split` proves it without a premise. Take a table for seven fields with 1,961 tails and four absent lists. Then one of these holds:

1. two fields or more are in all four lists,
2. each list has four fields or more, or
3. the lists are those of one of the eight classes, for some order of the lists and some names of the fields.

**This excludes no table that wasn't excluded before.** It turns the question of 6,401 into three separate ones (`exact`). The bounds stay at 6,400 to 6,427.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The proof

In the third case some list has three fields. Put it first, and put its three fields before the other four. Then there are 120 ways to spread the three fields over the other lists, and 330 ways for the four (`listed`). The kernel goes through all 39,600 pairs (`all_told`). A pattern counts as open if it passes these tests:

* each list has three fields or more, a list that alone lacks a field has four or more, and two lists that alone lack a field don't have the same three fields (`REP175.faces`),
* orders of the four lists can be chosen that obey the eleven order rules (`REP197A.known`).

**Ten classes are open, and no more** (`covered`). Step REP202 excludes one of them, its twelve patterns. Step REP203's shape B excludes another one, `0146 / 2356 / 456 / 456`.

**The pass uses nothing that a program wrote.** It doesn't start from step REP186A's or REP197A's list of patterns. It uses no faces, and it doesn't assume that the fields stand in a line.

**The star test isn't needed here.** The note's inventory uses it. In this corner it removes only patterns that the other tests remove as well, so the proof leaves it out.

| | Classes | Patterns |
| --- | ---: | ---: |
| open | 10 | 102 |
| without step REP202's twelve | 9 | 90 |
| without shape B | 8 | 84 |

`counted` has these numbers of patterns in the kernel, and they are the note's. By `all_open` and `different` all ten classes are open, and no two are the same.

## 3. For the steps about the classes

`Is xs rs c` says that the absent lists `rs` have the fields of the class `c`. `eight` has the classes in the note's letters and order, so class E is `eight.getD 4 []`.

**`Is.fields`** then gives names `ys` for the numbers 0 to 6, the lists in the order of the class, and for each list the fields that it has. It says nothing about the order of the fields in a list. By `exact` it is enough to refute `Is` for each class, and no step has to go through patterns again.

## 4. Controls

* **`each_used`**: four patterns with a list of three fields each fail just one of the four tests. So none can be left out.
* **`two_common`**: with two common fields a pattern is open and in none of the ten classes. So the first case of `split` is needed.
* **`any_order`**: three equal lists `456` are in class B, and so are `456`, `564` and `645`, which form a ring. A proof for a class has to allow both. Such a ring does occur in a smaller table (`REP202.ring_occurs`).
* **`old_twelve`**: the twelve are open, and step REP203's shapes don't exclude them or any of the eight.

## 5. What is proved and what isn't

* **Proved:** all the above. The numbers 102, 90 and 84 are counted in the kernel from the classes.
* **By program only:** the note's inventory, which I ran again. It gives the same ten, nine and eight classes.
* **Not touched:** the first two cases of `split`. For the first one steps REP196 and REP204 report 241 classes without a table, by program. For the second one step REP208 reports 275, and proves five.

## 6. First unmet obligation

**The eight classes themselves**, which steps REP214 to REP219 study. After that the first two cases of `split` are left.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail Cleap.Tests.REP213Corner`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build and the self-tests are left to CI. The pass takes the kernel about two and a half minutes, in 15 parts.

The note's inventory is its first Python block. Saved as `corner.py`, it runs in a second from the root of the repository with `python3 corner.py`.
