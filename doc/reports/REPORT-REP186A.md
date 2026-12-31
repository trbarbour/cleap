# Report: step REP186A (only four absent lists are left)

31 December 2026 · Claude for Timothy Barbour · The join of steps REP180 to REP186 in `doc/TASK-LEAN-AFTER-1508.md` (PR 1570), note `doc/NOTE-LEAN-1508-MASKS.md` · Base `65a986e47db01349a6934e1dfa818c56722d0b46` (#1628) · Lean 4.36.0 · Test `Cleap/Tests/REP186AJoin.lean` · Trace [REP186A](../trace/REP186A.md)

## 1. Answer

Step REP175A left three cases for 1,961 tails and seven fields. **Two of them can't happen. Only the case of four absent lists is left** (`remains`, `tails`).

| Case of step REP175A | Now | By |
| --- | --- | --- |
| `broken`: no four words give the spare ones | excluded (`no_broken`) | steps REP180 to REP184 |
| `empty`: the empty list and three absent ones | excluded | steps REP185 and REP185A |
| `absent`: four absent lists | 16,514 of 18,294 patterns are left | steps REP186 and REP183 |

Seven fields need 6,401 orders exactly if no table with 1,961 tails has four such absent lists (`exact`). That isn't known, so **the bounds stay at 6,400 and 6,427**.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. How the steps join

1. **Step REP180** gives masks and marks for the spare words of any table. A mask is the set of fields of a word. So nothing has to be assumed about them.
2. **At most two masks are equal** (`one_pair`). This was missing. Steps REP181 to REP184 treat four different masks, or exactly one equal pair. But `Broken` has two presences that are cut differently. Two masks allow only two pairs of answers for them, and three are needed (`two_values`).
3. **All different**: step REP183 gives four global words.
4. **One pair**: step REP182 gives the shape `D, D, S, W`, and step REP184 excludes it. Its premise about three tight faces is step REP183's `three_faces`.
5. **Four absent lists**: step REP186 says that two fields are each lacking in two lists. Step REP183 also says something here: a field in all four lists has a tight face, so there are at most three (`three_common`). That takes away another 550 patterns.

## 3. The review

A separate Claude session that wasn't told my conclusions read the statements of all the steps before the join was written. It found no wrong theorem and no premise without a proof. It found the missing lemma of point 2, and that step REP183's limit also helps with four absent lists. It also found three places in reports that could mislead. Two are corrected here:

* Step REP186's table named the last row "by program". It is theorem and program together.
* Step REP185A's report said that steps REP180 to REP184 concern four absent lists. They concern the case without four words.
* Step REP183's report calls what is left "repeated masks". One equal pair is meant; the other repetitions need `one_pair`.

The review read the proofs of the steps only in part. It didn't rebuild their modules. CI has built them all.

## 4. What is proved and what is counted

The cases are theorems in the kernel. The number 16,514 is evaluated in Lean (`countLeft`) and isn't a theorem, as in step REP175A. No theorem uses it. `scripts/rep186/counts.py` counts the same patterns without Lean: 16,514 in 1,041 classes, by theorem alone. With the faces that don't fit together it would be 13,689 in 871 classes. That part isn't proved.

A pattern that is left isn't a table. No table with 1,961 tails is known.

## 5. Controls

* **`both_occur`**: views alone exclude neither four different masks nor one equal pair. Steps REP183 and REP184 use the tails.
* **`all_equal`**: `one_pair` needs its premise. Four words with all fields have four equal masks.

## 6. What is left

**First unmet obligation**: to exclude four absent lists with at least two crowded fields and at most three fields in all of them. A field is crowded if two or more of the lists lack it.

* 5,186 of the patterns of step REP175A have two faces or fewer among step REP152's tables. For these the known tables say little, and another idea is needed.
* Faces that lack two lists aren't classified yet. They would be the next ones to use.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail Cleap.Tests.REP186AJoin`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build and the self-tests are left to CI. The module itself takes a few seconds.

**Shared files changed:** none. The reports of steps REP185A and REP186 and the script `scripts/rep186/counts.py` have small corrections. No declaration is generated. No production, CI, command or policy change.
