# Report: step REP182 (one repeated profile)

30 December 2026 · Claude for Timothy Barbour · Brief REP182 in `doc/TASK-LEAN-AFTER-1508.md` (PR 1570), note `doc/NOTE-LEAN-1508-MASKS.md` · Base `001d878051e87f7514eb0b44309bd2989dde4260` (#1569) · Lean 4.36.0 · Module `Cleap/Bridge/REP182Double.lean` · Test `Cleap/Tests/REP182Three.lean` · Trace [REP182](../trace/REP182.md)

## 1. Answer

A mask is the set of fields that a spare word has. Here four masks `D`, `D`, `S`, `T` belong to the views of seven fields, and `D`, `S`, `T` are different. **The note's section on three distinct masks holds, with one more premise.**

* **Without a contradiction there are four rows** (`Twice.three`). If no four rows show the views, there are three questions that each tell the two words of `D` apart, and their relative flips contradict each other. Each one compares two different fields of `D` (`Twice.fields`).
* **The masks are then almost known** (`Twice.short`). The three comparisons use six different fields. `D` and one other mask have all six, and just one of the two has the seventh field, `g`. The last mask lacks at least two of the six.
* **The premise is that at most four fields are in all four masks.** For a table step REP94 gives it (`few_of_table`). Without it the conclusion fails (`crowded_not`).
* **Both orders of the masks occur in views that agree** (`full_not`, `less_not`). So views alone don't exclude this case. That is left to step REP184, for actual tables.

The bounds for seven fields stay at 6,400 and 6,427.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The proof

1. **Few views are bad.** One field at most makes two different masks equal (`one_field`), and three masks don't become equal in pairs (`not_three`). So at most two of seven views have equal masks among `D`, `S`, `T`. Two questions use four fields at most, so some view sees both and has all masks different (`Twice.good`).
2. **The count on `D` is steady** (`Twice.steady_pair`). How often the two words of `D` say yes to two questions together is the same in all views where `D` is apart from `S` and `T`. If all masks are different there, the words of `S` and `T` are known and are subtracted.
3. **A deletion that merges only `S` with `T`.** Then `S` and `T` differ in the deleted field alone. Some field that both views see tells `D` from both of them, and it is asked too. This field exists since `S` and `T` agree everywhere else.
4. **The rows.** The first question that splits `D` fixes which word is which. Every other question is put into the right word by its count with the first one. If no three questions contradict each other, these two rows are right for any two questions (`Twice.rows_pair`).
5. **From pairs to all questions** (`Twice.shows`). In each view the words are taken together by their masks. At most three have the same mask, and fewer than four rows are determined by pairs (step REP171's `few_rows`).
6. **The six fields.** Three questions that contradict each other are never seen by one view where `D` is apart (`Twice.unseen`). So any field that they don't use makes `D` equal to `S` or `T`. Two such fields would leave five fields in all masks. So there is one such field, `g`.

The proof uses at least seven fields up to step 5, and exactly seven in step 6. It doesn't need the note's premise that each field is in some word.

## 3. What differs from the note

* The premise about four fields in all words isn't in the note. The coordinator's digest found that it is needed. `crowded` is the example in Lean: three exchanges among five fields, and two words that lack one field each. The views agree, no four rows show them, and `S` and `T` lack one field each. There would be five tight faces.
* The note names two presence anchors. The proof doesn't choose any, except in the case of step 3 above.

## 4. The counts

| Size of the fourth mask | 0 | 1 | 2 | 3 | 4 | 5 | sum |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `D` has all fields | 7 | 49 | 147 | 245 | 245 | 105 | 798 |
| `D` lacks one field | 7 | 49 | 147 | 245 | 245 | 105 | 798 |

They were counted in two ways. Lean's kernel counts what `Short` allows (`counts`, `counted`). The script `scripts/rep182/masks.py` goes through all 128³ triples of masks with the first conditions only: some field makes `D` equal to `S` or `T`, `D` has every other field, and at most four fields are in all masks. All of these triples have the shape, 1,596 in all. With five instead of four, 336 more triples appear that don't have it.

These are masks, not tables or orders of words.

## 5. Controls

* `merged`: `S` and `T` are equal in one view, and `D` has two exchanges in one word. The step finds four rows by its own theorem (`merged_shown`).
* `full_not`: this is `lone` of step REP171. `D` is full, `S` lacks one field and `T` is empty.
* `less_not`: a new family, with `D` and `S` the other way round and a fourth word with four fields.
* `wrong_masks`: with `D` and `S` exchanged the premises fail.

## 6. What is left

* **First unmet obligation**: the masks and marks themselves, which this step takes as premises (`Masks`, `Marks`). Step REP180 is to prove them.
* The shape `D`, `D`, `S`, `W` has to be excluded for tables. That is step REP184.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail Cleap.Tests.REP182Three`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py`, `value_readers.py` and `python3 scripts/rep182/masks.py`. The full build and the self-tests are left to CI. The test module takes about 12 seconds.

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
