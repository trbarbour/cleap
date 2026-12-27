# Report: step REP88 (how many families of the least size there are)

26 December 2026 · Claude for Timothy Barbour · Brief [REP88](../TASK-LEAN-AFTER-928.md) · Base `4e108426` (`main` with #927 and #928) · Lean 4.36.0 · Module `Cleap/Bridge/REP88Count.lean`, tests `Cleap/Tests/REP88Six.lean` · Trace [REP88](../trace/REP88.md)

## 1. Answer

**Both conjectures hold.** For `k ≥ 2` fields there are exactly `k!` times as many tight tables as normalized ones. The places are independent, so the number of families is a product over the places. A *place* is a set of fields that a test asks for before the result.

| Fields | Normalized tables | Tables | Families of the least size | Orders in each |
| --- | --- | --- | --- | --- |
| 1 | – | 1 | 1 | 3 |
| 2 | 1 | 2 | 2 | 7 |
| 3 | 1 | 6 | 48 | 18 |
| 4 | 3 | 72 | **5,971,968** | 57 |
| 5 | 21 | 2,520 | 2,520 · 72⁵ · 6¹⁰ · 2¹⁰ | 226 |
| 6 | 6 | 4,320 | 4,320 · 2,520⁶ · 72¹⁵ · 6²⁰ · 2¹⁵ | 1,099 |
| 7 or more | 0 | 0 | 0 | – |

The families are sets of tidy orders (step REP54) that decide every client, with as few orders as step REP46's bound allows. For up to six fields this bound is reached, so these are all smallest families. For seven it isn't (`seven_families`): that is REP62's `no_seven` again, here without the assumption that the pairs run in one order.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. What is counted

A set is a predicate, and `Counts P n` says that a list without repetitions has exactly the `n` things with `P`. So two lists with the same members count once, whatever their order. There is only one such number (`Counts.unique`).

## 3. The proofs

**`k!` times** (`tables`). A table is the same as an order of the fields together with a normalized table. REP61 gives both directions. Each table has an order in which its pairs run (`arrange_runs`), and only one (`runs_unique`). So no table is counted twice. The names of the fields don't matter (`normal_any`).

**The product** (`family_iff`, `counts_over`). REP46's condition looks at each place alone. The bound is a sum over the places. So a family that reaches it has the least number of tails at every place, and any such choices together make a family.

**The normalized numbers** (`normal_count`) are those of REP62's searches in the kernel, which had shown that no two results are the same. Two letters are new here, with a search of two steps.

## 4. None and one

* **No field is left:** the empty tail is the only choice (`place_none`).
* **One field `x` is left:** the empty tail and `x` (`place_one`). That isn't the tight table, which has the empty tail only and doesn't test `x` (`one_field`). There is one of each. So the formula with `k!` would give the right number here, for the wrong sets.

## 5. Examples and controls

* **Another order, and a repetition** (`orders_equal`, `repeated`). The table for three letters read backwards is another list and the same set. With one tail twice it is the same set again, but the list is too long and isn't tight.
* **A renaming** (`renamed`): two letters of a normalized table for four change places. The result is another table. It is tight and not normalized, and its pairs run along the new order of the letters.
* **REP46's table for four fields** is one of the 72 and isn't normalized (`four_there`).
* **Without the theorems:** `scripts/rep88/count.py` finds all tables for two to five letters without normalizing them, and all families for one, two and three fields without using that the places are independent. It gives 2, 6, 72 and 2,520, and 1, 2 and 48. This is a finite check in Python.

## 6. What is left

* **Seven fields.** The number of families with 6,398 orders, or whether there is one, is open.
* **Orders that aren't tidy** say the same as tidy ones (step REP68). A count of families with such orders would only count spellings.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP88Six      # seconds, after REP62's search of about a minute
python3 scripts/rep88/count.py       # half a minute
```

**Shared files changed:** none. Both modules are registered as examples, each by a file of its own. No declaration is generated. No production, CI, command or policy change.
