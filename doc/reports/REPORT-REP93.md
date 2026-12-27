# Report: step REP93 (the number of tails for each set of fields)

27 December 2026 · Claude for Timothy Barbour · Brief REP93 of the work packages after #976 (`TASK-LEAN-AFTER-976.md`, #1017) · Base `d4b040b4e08da41f331411834f5893cb8300a5ec` · Lean 4.36.0 · New module `Cleap/Bridge/REP93Support.lean` · Tests `Cleap/Tests/REP93Counts.lean` · Trace [REP93](../trace/REP93.md)

## 1. Answer

**The review's formula holds, and it needs nothing but the deletion equations.** Let `c(S)` be the number of tails whose fields are exactly those of `S`, and `a(S)` the same for the surplus. For each field `x` of `S`

```text
c(S) + c(S ∖ {x}) = (|S| − 1)! + a(S) + a(S ∖ {x})
```

**The review's conclusion holds too.** In a table without repetitions that has the empty tail, a list of the surplus that is no tail has three fields or more, if the empty list isn't in the surplus. Three is the best possible.

| Claim | Status |
| --- | --- |
| The formula, for any number of fields and any number of lists in the surplus | proved (`Glued.support`) |
| The same for one deletion alone, whether or not its surplus comes from lists | proved (`support_of`) |
| `c(S)` from `a(S)`, the size of `S` and the empty lists, without subtraction | proved (`Glued.level`) |
| `c − a` depends only on the size of `S` | proved (`Glued.gap`, `Glued.same_size`) |
| A surplus of one field is a tail; one of two fields is a tail, under the conditions above | proved (`Glued.single_there`, `Glued.pair_there`, `Glued.long`) |
| The empty list in the surplus | proved (`Glued.empty_once`), section 3 |

**Axioms:** `propext` and `Quot.sound` at most, pinned for five theorems.

## 2. Why

Erase `x` from all tails. A list with exactly the fields `S ∖ {x}` can come from a tail with the fields `S`, or from one that never had `x`. That gives the left side (`tails_without`). The other fields have `(|S| − 1)!` lists for `S ∖ {x}`, and the surplus gives the rest.

**Nothing is assumed about the tails or the surplus.** A tail can be there twice or have a field twice, and nobody says that the surplus has two lists. The set of fields of a list is what is counted, so repetitions don't matter.

**The numbers.** `level` is 0, 1, 0, 2, 4, 20, 100, 620, by `level (k + 2) = k · k! + level k`. Then

* for an even number `k` of fields, `c(S) + a(∅) = level k + a(S) + c(∅)`;
* for an odd number, `c(S) + c(∅) = level k + a(S) + a(∅)`.

**Short lists.** With one field, `c(S) + c(∅) = 1 + a(S) + a(∅)`. If `[x]` is in the surplus and no tail, then `c(S) = 0` and the empty tail is there twice. With two fields, `c(S) + a(∅) = a(S) + c(∅)`. If the empty tail is there and `a(∅) = 0`, a surplus on `S` asks for two tails there, so both orders.

## 3. The empty list

By the number of fields, `c(S) − a(S)` is as follows (`values`). For seven fields the sum over all sets is 1,957 in every row (`all_sets`), the least number of tails.

| `c(∅) − a(∅)` | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | without repetitions |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 1 | 0 | 1 | 1 | 5 | 19 | 101 | 619 | the empty tail, and no empty list in the surplus |
| 0 | 0 | 1 | 0 | 2 | 4 | 20 | 100 | 620 | both, or neither |
| −1 | −1 | 2 | −1 | 3 | 3 | 21 | 99 | 621 | impossible: two tails for one field |
| 2 | 2 | −1 | 2 | 0 | 6 | 18 | 102 | 618 | impossible: the empty tail is there twice |

So in a table without repetitions:

* **If the empty list is in the surplus**, it is there once, it is a tail, and no list of the surplus has one field (`Glued.empty_once`). Then a surplus of two fields can be absent (`empty_pair`), and so can one of four (`empty_four`).
* **If the empty tail is missing**, no list of the surplus has one field, and one of two fields can be absent (`needs_empty`).
* **A repeated list.** With the empty tail, and no empty list in the surplus, a list of two fields is in the surplus once at most, since there are only two orders. Without the empty tail it can be there twice, and both orders are tails (`twice_two`).

**A repeated empty tail** is outside of that: in `empty_twice` the empty list is in the surplus twice. The equations hold there, and so does the formula.

## 4. Controls

* Each condition on the short lists is needed: that the empty tail isn't repeated (`needs_distinct`), that it is there (`needs_empty`), and that the empty list isn't in the surplus (`needs_no_empty`).
* **The numbers don't make a table.** `wrong_order` has all of them right, for three fields, and one tail in a wrong order.
* `one_less`: a tight table without the tail `c, b` can have no surplus without `c, b` and the empty list. The formula shows it at once.
* `absent_three`: neither `a, b, c` nor `a, b, d` is a tail, and both are the surplus.

## 5. Finite evidence

`scripts/rep93/tables.py` shares no code with Lean. It goes through all sets of tails for two and three fields, and all surpluses of at most two lists. The formula holds in all 927 cases, and absent lists occur just where section 3 says.

**One more thing was seen, and isn't proved.** If the surplus is the empty list and a list of three fields, then the latter is always a tail. For three fields the program shows it. For four and five fields a solver found no table (the planning round's program, not part of this change). For four fields in the list there are tables again. So in the empty case the absent list may have two fields or at least four.

## 6. Recommendation

* **Step REP95** can take `Glued.long`: with six fields and two absent lists of the surplus, only lengths of three and more need a search, once the empty case is dealt with apart.
* Step REP84's `Surplus` (#985, not in this base) has the premise `Glued` as one of its three parts, so the two fit together without a proof.
* No change to a procedure, command or default is proposed.

## 7. Limits

* The theorems say what the numbers of a table have to be, not that there is a table. For seven fields this step gives none.
* The numbers say nothing about the orders (`wrong_order`).

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP93Counts
python3 scripts/rep93/tables.py              less than a second
```

**Shared files changed:** none. The two modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
