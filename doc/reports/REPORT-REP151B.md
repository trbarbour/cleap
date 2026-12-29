# Report: step REP151B (three long absent lists)

29 December 2026 · Claude for Timothy Barbour · An addition to the plan of PR 1379, proposed by the project's coordinator after step REP151 · Base `1e499cfa479962ddb8c80abd887fba46fb7de7c9` · Lean 4.36.0 · Modules `Cleap/Bridge/REP151BOpen.lean`, `Cleap/Tests/REP151B*.lean` · Trace [REP151B](../trace/REP151B.md)

## 1. Answer

* **No table for seven fields lacks three lists of four fields or more** (`no_long`). So the ten triples of lengths that step REP151 left are impossible, and two of the lists may be the same.
* **With step REP151, no table for seven fields lacks three lists at all** (`none`).
* **What is left before 6,400 orders** (`kinds`, `next_bound`, with steps REP140, REP138B and REP149): one extra list is empty, and the two others have the same three fields, or five fields each with three in common.

No bound changes: seven fields need 6,399 to 6,427 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The argument

1. Name the fields along their pairs (step REP152). Go through them in the order 0, 6, 3, 1, 5, 2, 4. For each field say which of the three lists have it. A list lacks three fields at most.
2. If one list lacks the field at most, the face without it is known word by word: it is one of 87 tables of step REP152, read forwards or backwards. It must agree with the faces before it. If two or three lists lack the field, nothing is said about the face.
3. This gives **3,288 ways** (`after_real`: every table has one of them). Nothing else about the sizes of the lists is used, and neither is step REP152's bound of 16 fields.
4. For each way one more face is impossible, or the whole table is. The words that a way gives contain those of a *lesson*, and the lists fit it. For each lesson the kernel checks one search.

| Lessons | Number | Used for |
| --- | --- | --- |
| six fields, as they are or read backwards | 318 | 3,220 ways |
| seven fields | 20 | 68 ways |

## 3. The search with several open lists

`Cleap/Bridge/REP151BOpen.lean` gives each absent list a set of candidates. A known list is a set with one candidate, and for an open list one knows only the fields. This replaces the checkers with one or two lists, known or open, of steps REP128, REP150 and REP151. Those stay as they are.

The certificate has 18,761 steps in 134 KB of source. Step REP151 has 28,425 steps.

## 4. Cost

| Modules | Kernel | Memory |
| --- | --- | --- |
| the searches (`REP151BSearch`, `Search0`, `Search1`) | about 4 minutes | 7 GB at most |
| the 3,288 ways (`REP151BPart0` to `Part3`) | about 5 minutes | 6.5 GB at most |

Both numbers for the memory contain about 2 GB for the imported modules. The modules import each other in a row, so that never two of them are checked at a time.

The first version of the ways needed more than 15 GB. Three things made the difference, and they can be used again:

* **A value that is looked up must be the same term each time.** The kernel keeps the result for a term, not for a value. So `key n (named a c)` was worked out seven times for the same number. Now such values are in short lists (`look`), and an index that is computed is replaced by a number from a list (`ended`).
* **Compare numbers, not words.** What a known face says about another face is one number (`tells`), and a lesson is one number too. The check is one `and`.
* **One tree of words** in place of a tree for each function of the words (`refuted₁`).

## 5. Controls

* **Five fields are too few** (`possible`): there a table can lack `1240`, `10243` and `40123`.
* **Mistakes are refused** (`lost`): for six kinds of lists a search without its last step, and a search without the words of its lesson.
* **A way about which nothing is known doesn't end** (`wrong`), whatever the hint.
* `counts`: 636 lessons for six fields with the mirror images, 20 for seven, 3,288 hints.
* Outside of Lean, `ways.py` lists the ways with its own program from the definitions. It finds the same 3,288 in the same order: otherwise the hints wouldn't fit.

## 6. What is left

The first unmet obligation for 6,400 orders is the empty list with two absent ones:

* **five fields each, three in common.** By step REP149 it is enough to exclude a list of five fields beside the empty one, for six fields.
* **the same three fields.** By a SAT solver, and not proved: for seven fields none of the six orders of the second list is possible beside the empty list and `0, 1, 2`.

The checker of this step can't be used for this as it is: its lists aren't in the table, and the empty one is.

## 7. Checks and reproduction

With success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP151BNone                          # about 10 minutes after the steps before it
rustc -O -o /tmp/search151b scripts/rep151b/search.rs       # only to find the certificates again
python3 scripts/rep151b/ways.py                             # its first lines say how
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
