# Report: step REP71 (one tail too many: the extra parts come from one list)

26 December 2026 · Claude for Timothy Barbour · Brief REP71 of the work packages after #867 (`TASK-LEAN-AFTER-867.md`, #928) · Base `a5558f9c` (`main` with #926) · Lean 4.36.0 · New modules `Cleap/Bridge/REP71Glue.lean`, `REP71One.lean` · Tests `Cleap/Tests/REP71Extra.lean` · Trace [REP71](../trace/REP71.md)

## 1. Answer

**The first section of the note is right, and it is now proved in Lean, for four fields or more.** With 1,958 tails for seven fields there is exactly one list `w` that explains the whole surplus (`seven`). If 1,957 tails aren't enough, only two cases are left: `w` isn't one of the tails, or `w` is the empty tail.

A *table* is a list of tails over the fields that are left. The condition of step REP46 asks that without any one field `m` the tails give every list over the others. For seven fields these are 1,957 lists, so a table with 1,958 tails gives one of them once more.

| Statement | Theorem | Fields |
| --- | --- | --- |
| Without `m`, exactly one list `s(m)` is there once more. `surplus` computes it. | `one_surplus` | 2 or more |
| `s(i)` without `j` is `s(j)` without `i`. | `surplus_agree` | 2 or more |
| Lists that agree so in pairs are what is left of one list `w`. `glue` computes it. | `glue_fits` | 4 or more |
| There is no second such `w`. | `parts_unique` | 3 or more |
| If `w` is one of the tails and not empty, the table without it is tight, so it has the least size. | `erase_tight` | 4 or more |
| So if there is no tight table, `w` is absent or empty. | `two_cases` | 4 or more |
| A tail that is listed twice is `w`. | `extra_twice` | 4 or more |

**What this doesn't say.** It raises no bound. That no 1,957 tails are enough is a hypothesis of the last statements (`no`), since step REP62 isn't on `main`. The two cases are the subject of steps REP72 to REP74.

**Axioms.** `propext` and `Quot.sound` at most, pinned for five theorems.

## 2. The hypotheses

* **Multiplicity.** Tails count as often as they are listed. Nothing asks that they differ. In the two cases that are left they do (`two_cases`).
* **Any tails.** The note takes tails without repetitions. A tail may in fact ask for a field twice, or be meant for a field that isn't there. `clean` crosses that out and keeps the size and the condition (`clean_oneMore`), so `seven` holds for any 1,958 tails. Without cleaning the statement would be wrong: a tail `a, a` leaves `a, a` over, which isn't one of the lists (`repeated`).
* **The empty tail** is part of the condition of step REP46.

## 3. The proof

1. **One surplus.** The lists over the other fields differ from each other, and all of them are there. One tail more leaves one over.
2. **They agree.** Erase `j` from all lists over the fields but `i`. Then a list `v` is there `|v| + 2` times: from `v` itself, and from `j` put in at each of `|v| + 1` places (`targets_count`). This is the same with `i` and `j` exchanged. The tails without both fields don't depend on the order either. So what is left over is the same too.
3. **One list.** `glue` takes the first field `i`. If `i` is in one of the other parts, it is in all of them. A field `x` belongs before `i` if it is before `i` in the parts, and any part with both tells the same. So `s(i)` is split into what comes before `i` and what comes after it.

**Where four fields are needed.** Only in step 3, and only for this: if `x` is before `y` in `s(i)`, and `y` before `i`, then `x` is before `i`. That needs a part with all three, so a field that is none of them. The note says this in other words, that every triple survives in some projection.

## 4. Three fields

The brief asks for the cycle. It isn't only a list of parts that fit nothing, but it occurs in a table that meets the condition (`cycle`):

```text
the tails:  (none)   x y   x z   y z   y z x   z x y
left over:  y z without x,   z x without y,   x y without z
```

Any two parts agree, and no list has all three. By the script, 12 of the 99 tables with one tail too many are of this kind. In all others the parts fit one list.

With two fields the parts don't tell the list: `a, b` and `b, a` have the same (`two_fit`).

## 5. Controls and examples

* **Every list occurs** as the extra one: a tight table and any list `w` more has the extra list `w` (`tight_extra`, `any_word`). It is computed for the empty list, one field, all four fields, and a tail that is there already (`computed`).
* **Both cases that are left do occur with four fields.** In `absent` the extra list is `a, b, c`, and it is no tail. In `empty_only` it is the empty tail. So for seven fields a proof has to use more than this structure.
* **Incompatible orders** (`disagree`): if one part has `b, c` and another `c, b`, no table has these parts.
* **A tail twice** (`twice`), and **two tails too many** (`two_more`), which are outside the hypotheses.

**A second reading:** `scripts/rep71/small.py` shares no code with Lean. It goes through all tables with one tail too many for three fields. For four fields it finds 42 tables whose extra list is the empty tail, the number in the note. With an extra list of one or two fields that isn't a tail it finds none, which the note argues for in case A.

## 6. First obstruction

None to the statement. In Lean's library, the usual lemmas on taking a member out of a list and on comparing lists without repetitions use the axiom of choice. Three short lemmas replace them (`take_out`, `same_perm`, `filter_no`).

## 7. Recommendation

* Steps REP72, REP73 and REP74 can start from `two_cases`. For REP73, `extra_only` gives the equations for an absent `w`.
* No change to a procedure, command or default is proposed.

## 8. What is left

* **The two cases for seven fields**, and that 1,957 tails aren't enough. Until these are on `main`, the least number for seven fields stays as it was.
* **From tables to families of orders**: the bound for orders follows from bounds for tables by `least_by` of step REP68. That is a step of its own.
* **Trust.** The statements here are about lists. What they mean for clients comes from steps REP46 and REP54, which are about C6's source language and its translation, not about CLeaP's generator (REPORT-C6).

## 9. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI. The new modules build in about a second each, and so does the script.

```text
lake build Cleap.Tests.REP71Extra
python3 scripts/rep71/small.py
```

**Shared files changed:** none. The three modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
