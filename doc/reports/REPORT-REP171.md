# Report: step REP171 (two different anchors)

30 December 2026 · Claude for Timothy Barbour · Brief REP171 in `doc/TASK-LEAN-AFTER-1440.md` (PR 1508), note `doc/NOTE-LEAN-1440-FOUR.md` · Base `1fcd2479902d90277df7eba6b6324efe83aff26a` (#1506) · Lean 4.36.0 · Module `Cleap/Bridge/REP171Anchors.lean` · Test `Cleap/Tests/REP171Two.lean` · Trace [REP171](../trace/REP171.md)

## 1. Answer

For each field four words without it are given, and any two of these views agree on what they share. Two presences differ: they are neither always equal nor always opposite. There are seven fields or more.

* **There is one candidate** (`glue₄`). If any four rows show the views, they are these, up to their order (`glued_unique`).
* **One test decides** (`glued_iff`). Four rows exist exactly if the candidate says yes to any two questions as often as the words do. The note also asks for a test of visible triples. That test follows from this one, so it isn't needed.
* **A failure needs every field** (`covers`): the two presences, the splitting question and the two questions that fail use them all between them. These have at most eight, so with nine fields nothing fails (`glued_nine`).
* **With seven fields it can fail, also with three variable presences.** Two families agree in all views, and no four rows show them (`five_not`, `lone_not`). So properties of the views alone can't prove 6,401. Something about actual tables is needed.

The bounds for seven fields stay at 6,400 and 6,427.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The proof

1. **Three cells.** Two different presences put the four words into at least three of four cells (`Different.three`). At most one cell has two words.
2. **Anchors.** If some question tells these two words apart, it is taken as a third anchor (`anchor`). Now words with the same answers to the anchors are the same in every view that has them (`anchor_spec`). This also covers equal words, which no question tells apart.
3. **The candidate.** A row takes each answer from the word with its answers to the anchors, in a view that has both. The anchors and one question use six fields, so there is such a view. The candidate is right in all views that have the anchors, for all questions at once (`seen`). This is stronger than the note's plan, where flips are compared one by one. Only the views without an anchor's field are left.
4. **The counting step** (`cells_same`). In a cell with one word, two answers together are the product of each. So one total settles the one larger cell. This is the note's calculation with 43,008 cases, proved for any four rows without going through cases.
5. **From pairs to all questions.** One of the two presences can be asked in any view. It cuts the four words into parts of three at most. Fewer than `2 ^ t` rows are determined by their columns taken `t` at a time (`few_rows`), so three rows are determined by pairs.

`few_rows` counts repeated rows, and is proved by splitting on one column. It is the short cut that the coordinator proposed for step REP170, without signed sums. Step REP170 has its own proof.

## 3. The two families that survive

| | `five` | `lone` |
| --- | --- | --- |
| Changes | five: without `0`, without `1`, without `2`, `3 4` exchanged, `5 6` exchanged | four: without `0`, and `1 2`, `3 4`, `5 6` exchanged |
| Words that would be needed | five, with one change each | the empty one and four, with one change each |
| Each view | loses one change, so four words are enough | loses one change, so four words are enough |
| Variable presences | `0`, `1`, `2`, and any two differ | all seven; `0` differs from the others |
| Questions that fail | `3 4` with `5 6` | `3 4` with `5 6` |

**The third presence doesn't remove the failure.** In `five` it can itself be the splitting question, and the pair still fails, since `0`, `1`, `2` and the two exchanges use all seven fields. In `lone` the three exchanges are the note's `100`, `010`, `001` among the three words that aren't empty (`lone_triangle`).

Both are small: with any one of the changes left out, four words are enough. I didn't search for other families, so I don't claim that these are all.

**What could still exclude them.** The table must have tails, and these families say nothing about tails. In `five` the four fields `3` to `6` are in every word, so step REP139 gives four tight faces. Step REP94 allows four, so its count alone isn't a contradiction, but it knows which four tables these are. In `lone` no field is in every word, so there may be no tight face at all.

## 4. Controls

* `twice`: with two equal words nothing splits them, and the candidate has their row twice.
* `turned`: two words with the same fields and two exchanges. One exchange becomes the third anchor, and the other lands in the right row.
* `same_presence`: presences that are always equal aren't different. That is step REP172's case.
* `spoilt`: with one word changed the views don't agree.
* `four_rows`: the even and the odd rows of three columns have the same pairs. So pairs aren't enough for four rows, and `few_rows` is sharp.

## 5. What is left

* **First unmet obligation**: exclude `five` and `lone`, and whatever else fails the test, for actual tables. `of_table` states this for a table with 1,961 tails: either four rows show its spare lists, or two questions fail.
* That rows are words is step REP174. One presence partition is step REP172.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, `gen-e3-company.py --check`, `value_readers.py` and the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`. The self-tests are left to CI. The two modules take a few seconds each.

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
