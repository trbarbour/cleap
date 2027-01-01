# Report: step REP191 (a field that two absent lists lack: two lists of three fields)

31 December 2026 · Claude for Timothy Barbour · Brief REP191 in `doc/TASK-LEAN-AFTER-1570.md` (PR 1635), note `doc/NOTE-LEAN-1570-FACES.md` · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` (`main` with #1632) · Lean 4.36.0 · Module `Cleap/Bridge/REP191Pair.lean` · Test `Cleap/Tests/REP191Triples.lean` · Trace [REP191](../trace/REP191.md)

## 1. Answer

**If a table for six fields lacks just two lists of three fields each, these have no field in common** (`apart`). So all 27 cases of the brief are impossible, and so are the six with equal fields. The disjoint pair `012` and `345` is possible (`disjoint`).

| Group | Lists | Fits | Lean |
| --- | ---: | --- | --- |
| 3 and 3 fields, none shared | 1 | `345` | `three_none`, `disjoint` |
| 3 and 3, one shared | 9 | none | `three_one` |
| 3 and 3, two shared | 18 | none | `three_two` |
| 3 and 3, all shared | 6 | none | `three_three`, by step REP110 |
| 3 and 4, two shared | 36 | none | `four_two` |
| 3 and 4, three shared | 24 | none | `four_three` |

**Most of this was already in `main`.** Step REP150's `no_near` says that a table for six fields that lacks a list of three fields doesn't lack another one of three or four fields of which one or two are new. Neither the review nor the note mentions it. So this step has **no new certificate**, and 60 of the 72 cases of step REP192 are done too. Only the 12 cases with 3 and 4 fields and one in common are left there.

**For seven fields** (`no_field`): if just two of the absent lists lack a field, and these two have three fields each, they have none in common. The bounds stay at 6,400 to 6,427.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The face of a field that two lists lack

Step REP186A leaves four absent lists. Let `p` and `q` be the only two that lack the field `x`. Then the tails without `x` are a table for the other six fields that lacks just `p` and `q` (`Two.face`).

How many of these tails become `u` when the field `m` is erased? One, one more if `p` becomes `u`, and one more if `q` does (`Two.counts`). If both do, the number is three. Nothing is assumed about `p` and `q` here: they may be the same list. The face has 328 tails (`Two.size`, `counted`).

## 3. One wording for steps REP191 to REP194

* `label p q` is `q` in the names that `p` gives. The fields of `p` are `0, 1, …` in their order, and the fields of `q` alone follow in the order of `q`. This is how the note writes its table.
* **`Only a b c qs`** says: whatever the six fields are, if a table lacks just `p` and `q`, with `a` and `b` fields and `c` in common, then `label p q` is one of `qs`.

Step REP195 can take such statements as its premises. The definitions were sent to the owners of steps REP192 to REP195 before the work began.

**`only_of`** proves such a statement from finitely many refutations. The labels for one group are a finite list, `cases`. A refutation of one list also serves the lists that it becomes when all tails are read backwards, when `p` and `q` change places, or both (`Refuted.of_turn`). The kernel checks that each list of `cases` is covered. The sizes of `cases` are those of the note (`counted`).

## 4. Controls

| Control | Lean |
| --- | --- |
| The group without a common field isn't excluded | `not_all`, `open_group` |
| 12 of the 27 lists have a refutation of their own, and the others turn into them | `classes` |
| Without the refutation of `034`, or of `013`, the check fails | `needs_refutation` |
| With five fields, `012` and `034` can both be absent | `five_fields` |

## 5. What didn't work

Before I found step REP150's theorem I looked for certificates. This may save others time.

* Step REP186's search with two known lists needs 6,700 to more than 40,000 steps for a single case. Where a demand has two tails, it tries each pair of tails in both orders.
* A search that takes such pairs once has about 170,000 steps for the 12 classes.
* Fixing the order of the fields along the pairs first gives about as many steps in total.
* Step REP150's search keeps what it has refuted. It is the one to use for the other groups.

## 6. What is not met

Lists of three and four fields with one in common, and all longer ones, are the matter of steps REP192 to REP194. That a pattern of REP186A fits no table needs all of them together (step REP195).

## 7. Checks and reproduction

All with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP191Triples     15 seconds for the two modules, after steps REP110 and REP150
```

**Shared files changed:** none. The modules are registered as examples by files of their own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
