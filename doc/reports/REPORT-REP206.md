# Report: step REP206 (two absent lists, the four fields of one contained in the five of the other)

1 January 2027 · Claude for Timothy Barbour · Brief REP206 of the work packages after #1635 (`TASK-LEAN-AFTER-1635.md`, #1702) · Base `b89a8f2a82032568907d006db9ce221a1d32dafa` (`main` with #1700) with step REP205 (#1730) · Lean 4.36.0 · Tests `Cleap/Tests/REP206Five.lean`, with the searches in `REP206Lessons.lean`, `REP206Part0.lean` to `REP206Part6.lean`, `REP206Search.lean` · Programs `scripts/rep206/` · Trace [REP206](../trace/REP206.md)

## 1. Answer

**Of 120 relative orders, eight are possible.** A table for six fields lacks just two lists, `p` with four fields and `q` with five, and `q` has all fields of `p`. Call the fields of `p` by `a, b, c, d` in its order, and the additional field of `q` by `x`. Then `q` is one of these (`four_common`):

| `q` | The same read backwards |
| --- | --- |
| `a b x d c` | `b a x c d` |
| `a c d x b` | `c x a b d` |
| `a x d c b` | `c b a x d` |
| `b c d a x` | `x d a b c` |

Each has a table (`possible`), so no more can be excluded (`sharp`). `seven` is the use for seven fields.

**Deleting the additional field doesn't determine the shorter order.** The brief asks for a proof or a counterexample, and it is a counterexample (`not_determined`): two tables lack the same `q = 0 1 2 3 4`, and the shorter list is `0 1 4 3` in one and `1 0 3 4` in the other.

**The weaker relation that holds:**

- `q` without its additional field is never `p` itself (`shorter`). It is one of eight other orders, for instance with the last two fields exchanged.
- If the additional field is the first or the last of `q`, then `q` does determine `p` (`longer`, `at_end`). With `q = 0 1 2 3 4`, `p` is `2 3 4 1` without the field 0, and `3 0 1 2` without the field 4.
- If it is one of the three others, two orders of `p` are left.

**Axioms.** `propext` and `Quot.sound` at most, pinned. The only premises of the theorems are that the table lacks just these two lists and that they have these lengths and fields.

**No branch is uncovered.** The 120 orders fall into 64 classes if reading backwards counts as the same, since eight turn into themselves. Four classes are the eight lists. The kernel refutes one list of each of the other 60, which covers 112 orders (`counted`), and each search is needed (`without_one`).

## 2. The effect on four absent lists for seven fields

Counted by program (`scripts/rep206/effect.py`), not proved. **The rule excludes no pattern**, locally or simultaneously:

| What is used | Without the rule | With it |
| --- | --- | --- |
| nothing else, step REP186A | 16,514 patterns, 1,041 classes | the same |
| the eleven older rules, each pair by itself | 6,605, 464 | the same |
| the eleven older rules, one order for each list | 6,490, 452 | the same |
| the eleven, known faces and stars (step REP197A) | 4,393, 325 | the same |
| these and step REP205's rule | 4,197, 312 | the same |

2,436 patterns have a field that just such a pair lacks. So the rule cuts orders, not patterns. In the 89 classes among them that fit the older rules, these choices of orders are left, for the lists with such a rule:

| | One order for each list | Each pair by itself |
| --- | --- | --- |
| without the rule | 35,664,000 | 209,018,880 |
| with the rule | 191,360 | 1,032,192 |
| with half of it (control) | 56,640 | 285,696 |

In a single class the rule leaves one choice of 15 to 225, and the same factor with one order and with each pair by itself.

**Reversal.** Reading everything backwards takes each choice to another. The last row keeps just one of each two orders that turn into each other. This would be wrong: the factors become 30 to 900. So a search that normalises by reversal may do that once for a whole table, not for each pair.

The bounds for seven fields stay at 6,400 to 6,427.

## 3. The search

It is step REP205's, with the same fixed list `0, 1, 2, 3` and the same four changes of names (`Cleap.Tests.REP205Start`).

| | |
| --- | --- |
| Lessons | 13,291 |
| Steps | 977,465 |
| Certificates as text | 3.4 MB |
| Search program | 11 minutes, one core; a second run gave the same certificates |
| Kernel | 11 minutes in all, one core; no single proof takes more than 16 seconds |
| Memory | 3.3 GB for one module |

One thing is new. Here both absent lists can serve the same demand. Then a demand can fail although a word for it is possible, and the program has to say why (`shut` in `search.rs`). A first version got this wrong, and **the kernel refused its certificates**. A long lesson is written by itself even if it is used once, so that no proof takes long. The program has no limit, so no cutoff counts as an answer.

A solver (Cadical) gave the same answer first: eight orders with a table and 112 without. Nothing relies on it.

## 4. Controls

| Theorem | What it shows |
| --- | --- |
| `without_one` | Without any one of the 60 searches, lists stay open. |
| `backwards` | The searches don't cover the eight, and each of these turns into another one. |
| `itself` | The additional field put into `p` at any place, without another change, gives no table. |
| `wrong_step` | A certificate without any one of its steps is refused, and so is one without its words. |
| `wrong_list` | A lesson is refused if one of the eight is added with which its words can stand. |
| `wrong_lesson` | A lesson can't use itself. |

## 5. What is open

**First unmet obligation:** patterns in which the rule meets others that fix the order of the same lists. It excludes none of the 4,393 or 4,197, but leaves far fewer orders for a search that goes on from there.

I propose no change to the library, and there is no decision for Tim.

## 6. Checks and reproduction

With step REP205, all with success: `lake build --wfail Cleap.Tests.REP206Five` (727 jobs, all modules of this step) and the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The build of the whole repository, `lake test` and the self-tests are left to CI.

```sh
lake build Cleap.Tests.REP206Five        # the certificates take about ten minutes
rustc --edition 2021 -O -C target-cpu=native -o /tmp/search206 scripts/rep206/search.rs
ulimit -s unlimited
/tmp/search206 1000 70 2 4 4 2 0 2 < scripts/rep206/lists.txt > lessons.txt
python3 scripts/rep206/write.py lessons.txt                                        # writes the modules
lake env lean scripts/rep186/tables.lean | python3 scripts/rep206/effect.py        # the counts, a minute; `joined` adds REP205's rule
```

The modules are registered as examples, by their own entry files. No library module, command, setting or CI file changed.
