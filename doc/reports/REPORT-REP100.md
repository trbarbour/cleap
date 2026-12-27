# Report: step REP100 (two tails too many are two lists)

27 December 2026 · Claude for Timothy Barbour · Brief [REP100](../TASK-LEAN-AFTER-976.md) · Base `6e7d9d4fc0d71d3ce9d7f1eb3a45b7058c4d3505` (`main` with #1056) · Lean 4.36.0 · Tests `Cleap/Tests/REP100Cases.lean` · Trace [REP100](../trace/REP100.md)

## 1. Answer

**Take any 1,959 tails that are enough for seven fields. Two lists `p` and `q` account for all that is there too much** (`seven`). Without any field `m`, the tails are the lists over the other fields, once each, and `p` and `q` without `m` once more. The two are computed from the table (`extras`), and no other two lists do it (`surplus_unique`).

The tails may be any lists. Repeated fields and unknown names are dropped first, which changes neither their number nor whether they are enough (`clean_twoMore`).

The theorem holds for seven fields or more and two tails above the least number (`TwoMore.surplus`). It joins REP81 (what is left over fits together), REP82 (then it comes from two lists) and REP84 (what the two lists mean).

**Whether 1,959 tails can be enough is still open.** If they can't, the theorem speaks of nothing for seven fields.

**Axioms.** `propext` and `Quot.sound` at most, pinned for every theorem.

## 2. The cases that are left

For five fields or more (`TwoMore.cases`), exactly one of these holds:

| Case | What is known |
| --- | --- |
| 1. A tail can be left out | It is `p` or `q`. The rest has one tail too many, as in REP71. |
| 2. No tail can, and both lists are absent | Neither is empty. They may be the same list. |
| 3. No tail can, and one list is the empty tail | The other is absent and not empty. |

In cases 2 and 3 no tail is there twice. `settled_iff` says that these two cases are exactly the tables in which no tail can be left out. Both lists can't be the empty tail there (`both_empty`): three tails would have to be empty without `m`, and only `[]` and `[m]` are.

For seven fields case 1 means that 1,958 tails are enough. REP89 is about that, and nothing of it is used here. `seven_settled` takes "1,958 are never enough" as a premise, and has cases 2 and 3 left.

**The faces.** `seven` also says that the face without `x` is tight exactly if both lists have `x`.

## 3. No case is void

With five fields 65 tails are the least number. Here are tables with 67 in which no tail can be left out:

| Table | `p` | `q` |
| --- | --- | --- |
| `apart` | `2 1 0` | `0 1 2` |
| `same` | `0 1 2 3 4` | the same |
| `empty` | the empty tail | `0 1 2 3 4` |

So the case split can't be made shorter by an argument that holds for five fields. A SAT solver found the tables. Lean counts them, and `scripts/rep100/tables.py` counts them again and tries to leave out each tail.

`copies` is case 1 with equal lists: a least table for six fields and any tail twice more.

## 4. Six fields are too few

REP83 has a table for six fields with 328 tails, two above the least number. `six_fails`: no tail of it can be left out, and no two lists account for its surplus. So seven in `TwoMore.surplus` can't be made less. The cases of section 2 need only five fields, but they start from the two lists.

## 5. Controls

* **Other lists** (`wrong_lists`): the table `apart` is refused with one list twice, and with the fields of `p` in another order. One list for `same` is refused.
* **A tail less** (`cut`): the count is wrong without the first tail, and without the last.

## 6. What is left

* **Cases 2 and 3 for seven fields.** Each field that both lists have gives a tight face. REP94, not used here, shows that at most four faces are tight together. With it `p` and `q` have at most four fields in common.
* The case of two equal lists is then a list of at most four fields.
* I didn't look for a table with 1,959 tails.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP100Cases
python3 scripts/rep100/tables.py             # a second
python3 scripts/rep100/tables.py --find      # needs python-sat
```

**Shared files changed:** none. The modules are registered as examples by files of their own. No declaration is generated. No production, CI, command or policy change.
