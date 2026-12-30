# Report: step REP175A (what is left of a table with 1,961 tails)

30 December 2026 · Claude for Timothy Barbour · The join of steps REP169 to REP175 in `doc/TASK-LEAN-AFTER-1440.md` (PR 1508), note `doc/NOTE-LEAN-1440-FOUR.md` · Base `903f364874fa5fdf6b89ff4a67b52365712aee5e` (#1552) · Lean 4.36.0 · Test `Cleap/Tests/REP175AJoin.lean` · Trace [REP175A](../trace/REP175A.md)

## 1. Answer

**The seven steps fit together, and they don't exclude a table with 1,961 tails.** Any 1,961 tails that pass for seven fields are in one of three cases once they are clean (`remains`, `tails`):

| Case | What is known | How much is left |
| --- | --- | --- |
| `absent` | four words give the spare ones, and none is a tail | 18,294 patterns, 56 of 70 combinations of lengths |
| `empty` | four words give the spare ones, one is empty, and three are no tails | 189 patterns, 29 of 56 combinations of lengths |
| `broken` | no four words give the spare ones | see section 3 |

Seven fields need 6,401 orders exactly if no table is left in any of these cases (`exact`). So the bounds stay at 6,400 and 6,427.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. How the steps join

1. **Step REP169** gives four spare words for each field, which agree. Either some field is in none of them, and then the words of its own view are the four global ones. Or at least three presences vary.
2. **Two presences that vary are cut differently or alike** (`alike_of`). Steps REP171 and REP172 each assume one of these, in different forms, and neither says that there is no third case. That is proved here.
3. **Different** (step REP171): four rows exist, or two questions fail. The rows are words by step REP174. So this ends in four global words or in `broken`.
4. **Alike** (step REP172): four global words exist, or one word is alone and the three others have every field. Step REP173 excludes the second (`lone_out`).
5. **With four global words** step REP175 applies, and only there. Step REP173 also takes away three lists that have every field (`few_full`). That is one more combination of lengths, 7, 7, 7 and 4, with 4 patterns (`quads_left`, `three_full`).

Step REP170 isn't needed. It says that four rows are determined by what they show on triples, and step REP171 has its own proof for its candidate.

## 3. The case without four words

`Broken` says what is known. Two presences are cut differently. In one view two questions get two yes in another number of words than in the four rows of the candidate. The two questions, the two presences and one more question need all seven fields.

**Views alone can't exclude this case**: step REP169's five odd words meet all of it (`views_apart`). They are no table. To exclude the case one has to use that the words are the spare ones of a table, as step REP173 does for one word alone.

## 4. The review

The brief wants the join only after a review of the seven steps. A separate Claude session that didn't know my conclusions read the final statements and checked the fit in Lean before this step began. It found no conflict between the premises. It found three things that this step now has: the missing lemma `alike_of`, the use of `no_single` for step REP172's last case, and that step REP173 takes one family from step REP175's list. The definitions that the steps copied from each other are the same (the examples at the start of the test).

## 5. What is proved and what is counted

The three cases, the lengths and the 189 patterns are theorems in the kernel. The number 18,294 is evaluated in Lean (`countLeft`) and isn't a theorem, as in step REP175. No theorem uses it. In classes, which don't count the order of the lists, 1,194 are left of step REP175's 1,195, since the 4 patterns are one class.

A pattern that is left isn't a table. No table with 1,961 tails is known, so no example of the three cases is either.

## 6. What is left

**First unmet obligation**: to exclude any one of the three cases for tables. All three are needed for 6,401.

* `broken` probably needs the cover equations of a table, near the two questions that fail.
* `empty` has the fewest patterns.
* `absent` can use the order of the fields inside the lists (steps REP141 and REP152), which nothing here does.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail Cleap.Tests.REP175AJoin`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build and the self-tests are left to CI. The module takes about four seconds.

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
