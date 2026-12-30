# Report: step REP174 (from consistent features to words)

30 December 2026 · Claude for Timothy Barbour · Brief: [TASK-LEAN-AFTER-1440.md](../TASK-LEAN-AFTER-1440.md), REP174 (PR 1508) · Base `9af8c3685439b64c221a5cb0a1358998bd9e1d58` · Lean 4.36.0 · Modules `Cleap/Bridge/REP174Words.lean`, `Cleap/Tests/REP174Rows.lean` · Trace [REP174](../trace/REP174.md)

## 1. Answer

**Global rows of answers are enough: they are always words.** A row answers each question, "is `x` there" and "does `x` come before `y`". Suppose some rows show the views of a table: without any field, they say together what the words of its view say, each as often. Then with four fields or more each row is the answers of exactly one word, and these words are global words of the views (`rows_glue`). So global words exist exactly if global rows do (`glued_iff`). For seven fields and four rows this is `four`.

Nothing here says whether the rows exist. That is the subject of steps REP170 to REP173. The bounds stay at 6,400 to 6,427 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The statements

```lean
def Shows (P : α → List (List α)) (xs : List α) (rows : List (α × α → Bool)) : Prop :=
  ∀ m ∈ xs, ∀ qs, (∀ q ∈ qs, Sees m q) → Like (fun w q => says q w) (fun r q => r q) qs (P m) rows
theorem rows_glue (h : Parts k P xs) (S : Shows P xs rows) (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) :
    Rest.Glues P xs (rows.map fun r => word r xs)
```

`Like` compares two lists of rows by all their answers to `qs` together, as multisets. `Rest.Glues` is step REP140's: clean words that leave each view, each word as often. The agreement of the views, which `Parts` has, isn't used. It follows.

`shows_iff` turns `Shows` into one check for each field, if the list has all fields.

## 3. The proof

* **Three fields are always seen together.** With four fields or more some view misses none of any three. So on these three each row says what some word says (`local_word`).
* **Lawful rows** (`lawful_of_shows`). Only fields that are there are compared, two of them never both ways, always one way, and transitively. Each law is about three fields at most, and holds for words.
* **The word** (`word`). The fields that are there are sorted in one after the other, each in front of the first field that it comes before. This is a function of the row, so no choice is needed. `says_word`: the word of a lawful row says what the row says. `lawful_iff`: no other rows come from words.
* **Leaving out a field** first or later gives the same word (`word_without`).
* **As multisets.** Without `m`, a word is known from its answers over the other fields. So lists of words with the same answers are the same up to their order.

Rows are never compared with each other, so equal rows give equal words, each as often.

## 4. Controls

* `three_not`: **four fields are needed.** With three, let four rows say `0` before `1`, `1` before `2`, `2` before `0`. They show every view, and the views agree. There are no words.
* `round_refused`: from four fields on the circle isn't lawful, so no rows that show views contain it (`refused`). `word` still gives a list, but this says something else.
* `absent_refused`, `both_refused`, `neither_refused`: a comparison with a field that isn't there, both ways, and no way.
* `mixed`, `twice`, `nothing`: seven fields with four different words, with the same word three times, and with four empty words. `back`: any clean words come back from their answers.
* `singles_not`: the words `0123` and `1032` against `0132` and `1023`, on five fields. Each single question gets the same number of yes, but the words are others. So `Shows` has to read questions together, and counts for single questions are not enough.

## 5. Cost

The two modules build in 1.4 s and 1.2 s.

## 6. What is left

For actual tables with 1,961 tails the first unmet obligation is the premise `Shows`: four global rows for the four spare words of each view. Without further premises it can fail, as step REP169's example with five odd words shows. The exclusion of four global words is step REP175's subject.

## 7. Checks and reproduction

With success: `lake build --wfail Cleap.Tests.REP174Rows`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build and the self-tests are left to CI.

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
