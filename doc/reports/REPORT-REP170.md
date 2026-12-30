# Report: step REP170 (few binary rows are determined by their small marginals)

30 December 2026 · Claude for Timothy Barbour · Brief REP170 of the work packages after #1440 (`TASK-LEAN-AFTER-1440.md`, #1508) · Base: `9af8c3685439b64c221a5cb0a1358998bd9e1d58` (`main` with #1504) · Lean 4.36.0 · Module `Cleap/Bridge/REP170Marginals.lean` · Tests `Cleap/Tests/REP170Rows.lean` · Program `scripts/rep170/` · Trace [REP170](../trace/REP170.md)

## 1. Answer

**Four binary rows are determined, up to their order, by what they show on single features, pairs and triples.** Rows may be equal, features may be constant, and there may be any finite number of features.

The theorem says more than the brief asks. **Fewer than `2 ^ t` rows are determined by what they show on each `t` features** (`like_of_few`). So triples determine up to seven rows (`like_of_triples`). The bound is sharp for every `t` (`sharp`): the rows with an even and with an odd number of ones on `t + 1` features are `2 ^ t` each, look the same on every `t`, and differ.

| `t` | rows that are always determined | first rows that are not |
| --- | --- | --- |
| 2 | 3 | 4: parity on three features (`pairs_fail`) |
| 3 | 7 | 8: parity on four features (`seven_most`) |

**Axioms:** `propext` and `Quot.sound` at most.

## 2. The argument

The note proposed to orient each column by its minority slot. The coordinator's digest of the round had a shorter proof by hand, and Lean confirms it. In terms of rows (`far`):

> Two lists of rows that look the same on each `t` features, and differ, have at least `2 ^ (t + 1)` rows together.

Induction on the features. Split both lists by the first feature `x`.

* **Both halves differ.** Each half looks the same on every `t - 1` other features, because `x` can be asked with them (`Like.part`). So each has at least `2 ^ t` rows.
* **Only one half differs.** The other half looks the same on all features. All looks the same on every `t` other features, so this half does too (`Like.other`), and it has `2 ^ (t + 1)` rows by itself.
* **None differs.** Then nothing does (`Like.join`).
* For `t = 0` both lists have equally many rows, and they aren't empty.

No minority slots, orientations or cases by the shape of the presences are needed.

## 3. For words

`words_of_triples`: up to seven words without repeated fields are determined by their features, taken up to three at a time. The features are step REP137's `says`: `(x, x)` for presence and `(x, y)` for order. One order of two fields is enough (`features`), so six fields have 21 features and 1,562 choices of at most three.

**For the wave.** `Like` has two row types, so a client can compare the words of a deletion with constructed rows directly, as in the wording that the threads of REP169 to REP175 share. The theorem needs both lists. **It doesn't say that views which fit together come from rows**: `no_rows` has three views on three features each, any two agree on what they share, and no list of rows shows them.

## 4. Examples and controls

* `client`, `views`: four words on seven fields, with an empty and a repeated word, without the field 6. The kernel compares them with a list that somebody else has found, on the 1,562 choices.
* `constants`: a client that knows only triples of four rows, two of them equal, with one feature in all rows and one in none.
* `repeated`: the same rows as a set, but another one twice. One feature tells the lists apart.
* `swapped`: two lists of four words with all six fields. They agree on every two features and differ on one triple, the order in three separate pairs of fields. So pairs don't suffice for words either.

`scripts/rep170/rows.py` shares no code with Lean. It lists all rows in ten small cases and agrees with the bound in each.

| Features | Rows | `t` | Lists of rows | Lists that look like another one |
| --- | --- | --- | --- | --- |
| 3 | 3 | 2 | 120 | 0 |
| 3 | 4 | 2 | 330 | 2 |
| 4 | 4 | 3 | 3,876 | 0 |
| 5 | 4 | 3 | 52,360 | 0 |
| 4 | 7 | 3 | 170,544 | 0 |
| 4 | 8 | 3 | 490,314 | 2 |

## 5. First unmet obligation

Existence: rows that show all given views. That is the subject of steps REP171, REP172 and REP174.

**Recommendation.** Use `like_of_triples` as the last step of a gluing proof, after every triple that a deletion shows has been compared with the constructed rows. No change to a procedure, command or default is proposed.

## 6. Limits

* A deletion of seven fields shows a triple of features only if the triple leaves a field unused. For a deletion's own six fields every triple counts, and that is the case that the theorem needs.
* The bounds for seven fields stay at 6,400 to 6,427 orders.

## 7. Checks and reproduction

All with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP170Rows             ten seconds
python3 scripts/rep170/rows.py --long         ten seconds
```

**Shared files changed:** none. The modules are registered as examples by files of their own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
