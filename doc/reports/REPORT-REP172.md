# Report: step REP172 (a shared presence split)

30 December 2026 · Claude for Timothy Barbour · Brief REP172 in `doc/TASK-LEAN-AFTER-1440.md` (PR 1508), note `doc/NOTE-LEAN-1440-FOUR.md` · Base `a4ae6e1d37113a699566fa60367f9668cdb151fb` (#1508) · Lean 4.36.0 · Module `Cleap/Bridge/REP172Split.lean` · Test `Cleap/Tests/REP172One.lean` · Trace [REP172](../trace/REP172.md)

## 1. Answer

For each of seven or more fields four words without it are given, and any two of these views agree. At least three fields vary, that is, some words have them and others don't. Every field that varies cuts the words like the first one, or the other way round. Then (`one_split`):

* **Two words and two**: there are four words with these views.
* **One word and three, and some field is missing from all three**: there are four words too.
* **One word and three, and all three have every field** (`Lone`): there are four words exactly if the three glue.

So only the last case is left, and it is step REP136's: three permutations for each field. With views alone it can't be excluded. The empty word beside REP136's example meets all premises, and no four words have these views (`obstructed`).

The result is about words, not only about answers to questions. So step REP174 isn't needed for this case.

The bounds for seven fields stay at 6,400 and 6,427.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The proof

1. **Sides.** A varying field, turned round if it is opposite to the first one, is a label. All labels in a view cut it alike (`labels_spec`), so the side of a word doesn't depend on the label that tells it (`side_eq`).
2. **Two views have a label in common**, since there are three. So what they share agrees on each side separately (`half_agree`), and **each side is a family that agrees by itself** (`split`).
3. **Conditional histograms.** The note needs these for up to three questions with six fields. They follow at once for any questions, because the sides agree as words.
4. **Two words** that agree in seven views come from two words by step REP82, and **one word** by step REP71. The note's argument with relative flips isn't needed again.
5. **Three words.** If a field is in none of them, the view without it has the words (`glue_absent`). Otherwise some word has the field. If the field varies it is a label, so all three have it. If it doesn't vary, all words have it.
6. **Exactly.** If the whole family glues, each side does (`halves_glue`). So nothing is lost by looking at the three words alone.

## 3. Where three labels are needed

Only in step 2, and there only for the two views without one of the labels: with two labels these views share none.

`two_labels` shows this for six fields, where only `0` and `1` vary. The views agree, both labels cut every view alike, but the sides of these two views don't agree. The words on one side are the known pair `2 3 4 5`, `3 2 5 4` against `3 2 4 5`, `2 3 5 4`, which no deletion tells apart.

For seven fields two labels seem to be enough by another argument: the two views share five fields, and two words over five fields are determined by their deletions (step REP82's `pair_unique`). I have this by hand only. It isn't needed, since step REP169 is to supply three.

## 4. Controls

* `pairs`: two words and two, where `2` is in exactly the words without `0`. Its label is turned.
* `short`: `0 1 2 3` and three words with only `4`, `5`, `6`.
* `obstructed` and `two_labels`, as above.

## 5. What is left

* **First unmet obligation**: `Lone`, for actual tables. Step REP173 is about it.
* The premise that all varying presences are alike is the opposite of step REP171's premise. The join has to say so in one statement.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, `gen-e3-company.py --check`, `value_readers.py` and the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`. The self-tests are left to CI. The two modules take a few seconds each.

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
