# Report: step REP194 (two absent lists with three fields and five)

31 December 2026 · Claude for Timothy Barbour · Brief REP194 of the work packages after #1570 (`TASK-LEAN-AFTER-1570.md`, #1635) · Base `e09f24f230f2c1b1ced7ee339ba192b522900799` (`main` with #1659), which has [REP150](REPORT-REP150.md), [REP186](REPORT-REP186.md) and REP191's common wording · Lean 4.36.0 · New modules `Cleap/Bridge/REP194Shared.lean`, `REP194Places.lean` · Tests `Cleap/Tests/REP194Five.lean`, with the searches in `REP194Start.lean`, `REP194Lessons.lean`, `REP194Part0.lean` to `REP194Part7.lean`, `REP194Search.lean` · Programs `scripts/rep194/` · Trace [REP194](../trace/REP194.md)

## 1. Answer

**The twelve lists are all that there are, and a client can test them by looking at one end of the longer list.** A table for six fields lacks just two lists, `p` with three fields and `q` with five. They share two fields or three. Then, and only then, the shared fields stand together **at one end of `q`** in one of these ways (`exactly`):

| Shared | At the front of `q` | At the end of `q` |
| --- | --- | --- |
| all three of `p = a, b, c` | `abc`, `bca`, `cab` or `cba` | the same four |
| just two | `a, b` in any order | `b, c` in any order |

So three shared fields come in the order of `p`, turned round, or backwards. Two shared fields are the first two of `p` at the front, or the last two at the end. What the other fields of `q` do doesn't matter.

In Lean this is `placed p q : Bool`, in a small module that imports nothing of the search:

```lean
theorem exactly (hx : xs.Nodup) (h₆ : xs.length = 6) (hp : p.Nodup) (hq : q.Nodup) (op : ∀ x ∈ p, x ∈ xs)
    (oq : ∀ x ∈ q, x ∈ xs) (lp : p.length = 3) (lq : q.length = 5) : (∃ ws, Lacks ws [p, q] xs) ↔ placed p q = true
```

`seven` is the use for seven fields: if just two absent lists lack a field, and they have three fields and five, then `placed` holds for them. `placed_iff` says it with the parts of `q`, and `placed_label` that only the relative positions count. `two_common` and `three_common` have the wording that steps REP191 to REP194 share.

**No branch is uncovered.** The 120 lists fall into 64 classes if reading backwards counts as the same (`counted`). Six classes are the twelve lists. The kernel refutes one list of each of the other 58 (`searched_none`), and each of these is needed (`without_one`).

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The twelve lists are there

Step REP150 has tables for six of them, and the other six are these read backwards (`possible`). `there_is` gives such a table for any six fields. So no weaker condition than `placed` is true, and no stronger one is needed.

## 3. The search

Step REP186's fast search is too weak here. Its certificates are trees, and for all 58 lists they pass its limit of 6,000 steps. A first program needed about 2.5 million steps for trees.

`REP194Shared` is a search in which cases share results. **A lesson** has some words and some lists `q`: no table that lacks just `0, 1, 2` and one of these lists has all of the words. The proof of a lesson may use earlier ones. It may also give the fields other names first: twelve changes of names, half of them with reading backwards, keep `0, 1, 2`. A lesson with no words refutes its lists. `teach_sound` proves this once for any fields and any `p`.

| | |
| --- | --- |
| Lessons | 11,871 |
| Steps | 1,205,050 |
| Uses of a lesson | 146,098 |
| Lists for one lesson | up to 616 |
| Certificates as text | 4.0 MB, six bits for each character |
| Search program | 28 minutes, one core |
| Kernel | 17 minutes in all, one core; no theorem above 17 seconds |
| Memory | up to 5 GB for one module |

**No cutoff counts as an answer.** The program has no limit on its search, and the kernel checks what it writes. Nothing relies on the program.

**What made the kernel fast**, for later certificates:

* The lists of a lesson are kept twice, as digits to go through and as one number to look things up. With the digits alone, looking up took most of the time. `sets_` checks once that the two agree.
* `List.filter` and `List.all` take the kernel two to three times as long as the same functions by `List.rec` (`keep`, `every`).
* Masks and renamed words are read from tables, which are checked once (`masks_right`, `rows_right`, `images_right`).

The eight modules with certificates form two rows by their imports, so Lake builds two at once and not all.

## 4. Controls

| Theorem | What it shows |
| --- | --- |
| `without_one` | Without any one of the 58 searches, lists stay open. |
| `five_fields` | **With five fields the result is false.** A table for five fields lacks just `0, 1, 2` and `0, 2, 1, 3, 4`. By program, all 120 orders of the five fields are possible. |
| `examples` | `placed` with letters, for lists that fit and for near misses. |
| `wrong_step` | A certificate without any one of its steps is refused. |
| `wrong_list` | A lesson is refused if a possible list is added with which its words can stand, or if its words are left out. |
| `wrong_lesson` | A lesson can't use itself. |

## 5. What is open

**First unmet obligation:** faces with three absent lists or more, or lists of other lengths. This step is about just two lists, with three fields and five. For seven fields, `seven` narrows the four absent lists that REP186A leaves, and the count of the patterns that go is for the join of REP191 to REP194.

The condition is proved by search. I have no proof by hand that explains why the shared fields must stand at an end.

I propose no change to the library, and there is no decision for Tim.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail` (4,284 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 119,982 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```sh
lake build Cleap.Tests.REP194Five        # about ten minutes, with the certificates
rustc --edition 2021 -O -C target-cpu=native -o /tmp/search194 scripts/rep194/search.rs
ulimit -s unlimited
/tmp/search194 1000 70 2 4 12 2 0 1 < scripts/rep194/lists.txt > lessons.txt    # half an hour, 1 GB
python3 scripts/rep194/write.py lessons.txt                                     # writes the modules
```

The modules are registered as examples, by their own entry files. No library module, command, setting or CI file changed.
