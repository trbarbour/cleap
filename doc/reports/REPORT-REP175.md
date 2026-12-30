# Report: step REP175 (four extra lists: which patterns are left)

30 December 2026 · Claude for Timothy Barbour · Brief REP175 in `doc/TASK-LEAN-AFTER-1440.md` (PR 1508), note `doc/NOTE-LEAN-1440-FOUR.md` · Base `a4ae6e1d37113a699566fa60367f9668cdb151fb` (#1508) · Lean 4.36.0 · Module `Cleap/Bridge/REP175Lists.lean` · Test `Cleap/Tests/REP175Four.lean` · Scripts `scripts/rep175/` · Trace [REP175](../trace/REP175.md)

## 1. Answer

Take any 1,961 tails that pass for seven fields, and assume that four lists give their spare ones (`tails`). No tail can be left out, since fewer are never enough. Then there are two cases (`four`):

* **All four lists are absent.** Each has three fields or more, and 57 of the 70 combinations of lengths are left (`lengths`, `quads_left`).
* **One list is empty and three are absent.** Each of these has two fields or more, and 29 of 56 combinations are left (`triples`).

A *pattern* says for each field which lists have it. Of the patterns, 18,298 and 189 are left. So these tests alone exclude neither case, and the bounds for seven fields stay at 6,400 and 6,427.

**An excluded family** (`two_full`): one of four absent lists has three fields, and two have all seven. The fourth can be any list.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The tests

A face is the table without one field. The extra lists without that field are the ones of the face.

| Lists left in a face | Four absent lists | The empty list and three absent ones |
| --- | --- | --- |
| none | four faces at most (step REP94) | can't happen, since the empty list is always left |
| one | it has four fields or more (step REP95) | if it is the empty one: three faces at most (step REP111) |
| two | they don't have the same three fields (step REP110) | if one is the empty one: the other has five fields or more (step REP149) |

Except for the lengths, all this is proved for any number of extra lists (`faces`).

## 3. Counts

Patterns are counted without the order of the fields. A class also takes together patterns that differ in the order of the lists.

| Four absent lists | Patterns | Classes | Lengths |
| --- | ---: | ---: | ---: |
| all | 170,544 | 9,343 | 330 |
| three fields or more in each | 49,934 | 2,960 | 70 |
| no list left | 49,798 | 2,938 | 66 |
| one list left | 19,405 | 1,302 | 59 |
| two lists left | 18,298 | 1,195 | 57 |

| The empty list and three absent ones | Patterns | Classes | Lengths |
| --- | ---: | ---: | ---: |
| all | 3,432 | 734 | 120 |
| two fields or more in each | 2,271 | 500 | 56 |
| only the empty list left | 2,151 | 464 | 49 |
| one list left with it | 189 | 58 | 29 |

**What is proved.** The patterns of the second table are a theorem in the kernel (`counts_empty`), and so are its 29 lengths. The patterns of the first table are evaluated in Lean (`countsAbsent`) and aren't a theorem, because the kernel would need more than 12 GB. `scripts/rep175/counts.py` counts all columns independently, with the same results. No theorem uses a number of patterns.

**The 57 lengths** are proved without counting patterns. For lengths `a`, `b`, `c`, `d` in any order:

* `a + b + c + d ≤ 25`.
* If `d = 3`, then `a + b + c ≤ 17`. A field that the short list lacks isn't in all three others.
* If `c = d = 3`, then `a + b ≤ 12`.

## 4. The order doesn't matter

Another order of the lists or of the fields gives the same answers (`Fits.perm`, `Fits.fields`, `Apart.perm`, `Apart.fields`), and other names for the fields give the same pattern (`pattern_names`). No pattern is missing from the enumeration (`pattern_there`). The tests of a pattern say exactly what the faces say (`fits_iff`, `apart_iff`).

## 5. A pattern that passes isn't a table

Each test looks at one face at a time, and at fields only, not at the order inside a list. So a pattern that passes says nothing about a table.

`three_full` is a clear case: three full lists and one with four fields pass all tests. Step REP173 is about such tables and says that it excludes them. That step hasn't landed yet, so nothing here uses it.

More tests are possible with results of the library that aren't used here: the order inside a list that is alone (step REP141), and faces that must fit together (step REP152).

## 6. Controls

* **Tables with four extra lists exist** for three, four and five fields: `empty_three`, `full_four`, `full_five`. The last has four full lists, and in all five faces no list is left. So the first test really needs more fields.
* `needed`: three patterns, each of which fails exactly one test.
* `other_lists`: another list is refused, and so is a table without one of its tails.

## 7. What is left

* **First unmet obligation**: to exclude a pattern that passes, for example with the order of the fields inside the lists.
* The premise that four lists give the spare ones is that of steps REP169 to REP174. The join has to supply it.

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, `gen-e3-company.py --check`, `value_readers.py` and the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`. The self-tests are left to CI. The test takes about 20 seconds.

`python3 scripts/rep175/counts.py` prints the counts. `python3 scripts/rep175/tables.py` finds the three tables and needs python-sat.

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
