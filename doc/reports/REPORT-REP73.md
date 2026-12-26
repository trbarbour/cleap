# Report: step REP73 (the extra list is no tail: one order, or a cycle of three)

26 December 2026 · Claude for Timothy Barbour · Brief REP73 of the work packages after #867 (`TASK-LEAN-AFTER-867.md`, #928) · Base `a5558f9c` (`main` with #926) · Lean 4.36.0 · New module `Cleap/Bridge/REP73Absent.lean` · Tests `Cleap/Tests/REP73Shapes.lean` · Trace [REP73](../trace/REP73.md)

## 1. Answer

**The hand argument of the note is right, and it is now proved in Lean, for any number of fields from three on.** It also gives one thing more: the extra list goes round in the same direction as the cycle, which halves the work for the cycles.

A *table* is a list of tails over the fields that are left. Here erasing any one field `m` gives every list over the others once, and what is left of one list `w` once more. This `w` itself is no tail. Nothing else is assumed (`Missing`), in particular not how such a table came about.

| Statement | Theorem |
| --- | --- |
| The tails without a field `i` of `w` are a tight table for the other fields. | `face` |
| `w` has three fields or more. | `three` |
| Of the two orders of a pair exactly one is a tail. | `one_way` |
| Three pairs that go round are only possible if `w` has just these three fields. | `cycle_only` |
| Then every other field comes before all three, or after all three. | `outside` |
| **And `w` goes round as the cycle does:** for `a → b → c → a` it is `a b c`, `b c a` or `c a b`. | `turn` |

**So there are two shapes** (`shape`). Either the pairs run along one listing of all fields. Or the listing has the cycle as a block, and then the tables without one field have these orders:

```text
listing            p  a b c  q      with a → b → c → a
without a          p  b c    q
without b          p  c a    q      the other two are exchanged
without c          p  a b    q
```

Both listings are computed, by `arrange` of step REP61. For another field of `w`, in the first shape, the order is the listing without that field.

**What this doesn't say.** It doesn't exclude such tables for seven fields, and raises no bound. The brief says to stop before the enumeration.

**Axioms.** `propext` and `Quot.sound` at most, pinned for six theorems.

## 2. The proof

1. **Tight tables.** What is left of `w` without another field `m` has `i` in it. So the lists without `i` are there once each, and a tail that gives one of them has no `i` either.
2. **Three fields.** The empty list isn't possible, since the empty tail is there. For `w = a`, the empty list has to come from two tails without `a`. These could only be the empty tail and `a`, which is none. For `w = a, b`, the list `b` has to come from two tails without `a`: from `b` and `b, a`. But `b` and the empty tail are the same without `b`.
3. **Pairs and cycles.** For any two fields there is a third in `w`, and the table without it is tight. By step REP61 it has one order for each pair, and no cycle. A cycle would be in the table without any field of `w` outside it. So `w` has no such field.
4. **Outside fields.** If `o` comes after `a` and before `b`, then `a → o`, and either `o → c`, which gives the cycle `a, o, c`, or `c → o`, which gives `o, b, c`. Neither has the fields of `w`.
5. **The direction.** Let `w` be `x, y, z`, and the cycle `x → z → y → x`. Without `z` the list `x, y` needs two tails. As `x, y` is none, `x, z, y` is one. In the same way `y, x, z` is one, from the list `y, z`. But these two and `x, z` are all the same without `y`, and only two are allowed.

## 3. What this means for the search

The note's program tries all six orders of `w` for each boundary with a cycle. By `turn` three are enough. With its numbers of boundaries, 110 without a cycle, 100 with one, and 2 for four fields, that leaves 110·6 + 100·3 + 2·24 = 1,008 of the 1,308 cases. The numbers of boundaries are the note's. I haven't checked them.

## 4. Examples and controls

* **Both directions, and the outside field on both sides:** `round_after`, `round_before`, `round_back`, all with four fields. `three_round` has three fields and nothing outside.
* **Without a cycle:** `in_order` for an extra list of three fields, `in_order_four` for one of all four.
* **The orders of the tables without one field** are computed in `blocks`. No order of all four fields gives the three of them.
* **A field inside the cycle** (`split`), an extra list **against the cycle** (`against`), and one with **one or two fields** (`small`) are impossible in any such table.
* **The hypothesis that `w` is no tail is needed:** a tight table and the tail `a` more meet the equations for `w = a` (`present`).

**A second reading:** `scripts/rep73/shapes.py` shares no code with Lean. It finds all such tables for three and four fields, 18 and 984, and checks each for the statements above. 6 and 48 of them have a cycle.

## 5. First obstruction

None. The core library decides whether two lists are rearrangements by a proof with the axiom of choice. The tests have a small check of their own (`rearranged`).

## 6. Recommendation

* Step REP74, or any proof for seven fields, can use `shape` for the order of its tables, and `turn` to leave out three orders of `w` for each cycle.
* No change to a procedure, command or default is proposed.

## 7. What is left

* **That there is no such table for seven fields.** So far this rests on programs, not on a proof.
* **The join with step REP71**, which derives these equations from 1,958 tails. This step doesn't use it, as the brief asks. The equations are stated in the same form in both.
* **Trust.** The statements here are about lists. What they mean for clients comes from steps REP46 and REP54, which are about C6's source language and its translation, not about CLeaP's generator (REPORT-C6).

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI. The new modules build in a few seconds, and the script takes about one.

```text
lake build Cleap.Tests.REP73Shapes
python3 scripts/rep73/shapes.py
```

**Shared files changed:** none. The two modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
