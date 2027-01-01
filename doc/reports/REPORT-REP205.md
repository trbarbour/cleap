# Report: step REP205 (two absent lists with four fields and five, three of them common)

1 January 2027 · Claude for Timothy Barbour · Brief REP205 of the work packages after #1635 (`TASK-LEAN-AFTER-1635.md`, #1702) · Base `b89a8f2a82032568907d006db9ce221a1d32dafa` (`main` with #1700) · Lean 4.36.0 · Tests `Cleap/Tests/REP205Five.lean`, `REP205Effect.lean`, with the searches in `REP205Start.lean`, `REP205Lessons.lean`, `REP205Part0.lean` to `REP205Part12.lean`, `REP205Search.lean` · Programs `scripts/rep205/` · Trace [REP205](../trace/REP205.md)

## 1. Answer

**Of 240 relative orders, eight are possible.** A table for six fields lacks just two lists, `p` with four fields and `q` with five. They share three. Call the fields of `p` by `a, b, c, d` in its order, and the two others of `q` by `x, y` in the order of `q`. Then `q` is one of these (`three_common`):

| `q` | The same read backwards |
| --- | --- |
| `a c d x y` | `x y a b d` |
| `a x y b c` | `b c x y d` |
| `a x y c b` | `c b x y d` |
| `c b a x y` | `x y d c b` |

Each of the eight has a table (`possible`), so no more can be excluded (`sharp`). One thing that they share is short: **the two fields that only `q` has are neighbours in `q`** (`together_`). This isn't enough by itself.

```lean
theorem three_common : Only 4 5 3 survivors          -- step REP191's wording, for any six fields
theorem sharp (h : Only 4 5 3 qs) : ∀ u ∈ survivors, u ∈ qs
```

`seven` is the use for seven fields: if just two absent lists lack a field, and they have these lengths and three common fields, then the second is one of the eight.

**No branch is uncovered.** The 240 orders fall into 120 classes if reading backwards counts as the same. Four classes are the eight lists. The kernel refutes one list of each of the other 116 (`searched_none`), which covers 232 orders (`counted`), and each of the 116 is needed (`without_one`).

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The effect on four absent lists for seven fields

**Alone the new rule excludes nothing. With everything known it excludes 196 patterns more.** Counted by program (`scripts/rep205/effect.py`), not proved:

| What is used | Patterns left | Classes |
| --- | --- | --- |
| nothing, step REP186A | 16,514 | 1,041 |
| among these, with a pair of this kind at some field | 3,392 | 180 |
| the new rule alone, with or without one order for each list | 16,514 | 1,041 |
| the eleven older rules, one order for each list | 6,490 | 452 |
| the eleven and the new one, each pair by itself | 6,605 | 464 |
| the eleven and the new one, one order for each list | 6,484 | 451 |
| the eleven, known faces and stars (step REP197A) | 4,393 | 325 |
| **the same and the new one** | **4,197** | **312** |

A rule that leaves some order to each pair can't exclude a pattern by itself. It works only through lists that take part in several faces. Lean evaluates the 6,484 as well (`countNew`).

**One class is now excluded by theorem**, and it needs just two rules, this one and step REP193's for two lists of four fields. No table for seven fields lacks just four lists with the fields

`0 1 3 5 6`, `0 2 4 5 6`, `1 2 5 6`, `3 4 5 6`

in whatever orders (`no_table`, no premise). Neither rule is enough alone, and the eleven older ones aren't either (`needs_both`).

**Names that differ from face to face hide this** (`two_orders`). These four lists have five faces, and each is possible by itself (`conflict`). One choice of orders is right at four of the five. The fifth is right as well if list `0 1 3 5 6` gets another order there, but that order is wrong at its other face. So a check that names each face by itself accepts the pattern, and it must not.

The bounds for seven fields stay at 6,400 to 6,427.

## 3. The search

It is step REP194's, where cases share results (`REP194Shared`). A lesson says that no table without `0, 1, 2, 3` and one of some lists has all of some words, and later proofs may use it, also under other names of the fields. Here only four changes of names keep the fixed list, instead of twelve, so the cases share less.

| | |
| --- | --- |
| Lessons | 21,165 |
| Steps | 1,928,541 |
| Certificates as text | 7.7 MB, six bits for each character |
| Search program | 35 minutes, one core, 2 GB |
| Kernel | 29 minutes in all, one core, on a busy machine; each single proof was timed: none takes more than 18 seconds |
| Memory | 3.3 GB for one module, measured |

Plain trees as in step REP193 would take about five million steps, by an estimate from 41 of the 116 lists. The program goes through the lists twice, which saves a tenth of the steps. **No cutoff counts as an answer**: the program has no limit, and the kernel checks what it writes.

A solver (Cadical) gave the same answer first: eight orders with a table and 232 without. Nothing relies on it.

## 4. Controls

| Theorem | What it shows |
| --- | --- |
| `without_one` | Without any one of the 116 searches, lists stay open. |
| `backwards` | The searches don't cover the eight, and each of these turns into another one. |
| `swapped` | With two neighbours of a possible list exchanged there is no table. |
| `wrong_step` | A certificate without any one of its steps is refused, and so is one without its words. |
| `wrong_list` | A lesson is refused if a possible list is added with which its words can stand. |
| `wrong_lesson` | A lesson can't use itself. |
| `needs_both`, `two_orders` | Section 2. |

## 5. What is open

**First unmet obligation:** the 4,197 patterns. The new count is by program. A theorem for it needs step REP197A's join with this rule as a twelfth one, which is for a join after review. Lists with four fields and five that share all four are step REP206.

I propose no change to the library, and there is no decision for Tim.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail Cleap.Tests.REP205Effect` (1,137 jobs, all modules of this step) and the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The build of the whole repository, `lake test` and the self-tests are left to CI.

```sh
lake build Cleap.Tests.REP205Effect        # the certificates take about 20 minutes
rustc --edition 2021 -O -C target-cpu=native -o /tmp/search205 scripts/rep205/search.rs
ulimit -s unlimited
/tmp/search205 1000 70 2 4 4 2 0 2 < scripts/rep205/lists.txt > lessons.txt
python3 scripts/rep205/write.py lessons.txt                                        # writes the modules
lake env lean scripts/rep186/tables.lean | python3 scripts/rep205/effect.py        # the counts, half a minute
```

The modules are registered as examples, by their own entry files. No library module, command, setting or CI file changed.
