# Report: step REP207 (two absent lists with the same five fields)

1 January 2027 · Claude for Timothy Barbour · Brief REP207 of the work packages after #1635 (`TASK-LEAN-AFTER-1635.md`, #1702) · Base `b89a8f2a82032568907d006db9ce221a1d32dafa` (`main` with #1700), which has [REP191](REPORT-REP191.md)'s common wording, [REP194](REPORT-REP194.md)'s search and [REP197](REPORT-REP197.md) · Lean 4.36.0 · Tests `Cleap/Tests/REP207Five.lean` and `REP207Orders.lean`, with the searches in `REP207Start.lean`, `REP207Lessons.lean`, `REP207Part0.lean` to `REP207Part7.lean`, `REP207Search.lean` · Programs `scripts/rep207/` · Trace [REP207](../trace/REP207.md)

## 1. Answer

**Of the 120 orders just 14 are possible, and the two lists are never the same one.** A table for six fields lacks just two lists `p` and `q` with the same five fields. Write `p` as `a b c d e`. Then `q` is one of these, and each of them has a table (`exactly`):

| Class | Orders of `q` |
| --- | --- |
| its own inverse | `abedc`, `cbade` |
| its own inverse | `acbed`, `badce` |
| its own inverse | `aecdb`, `dbcae` |
| an order, its inverse, and both backwards | `badec`, `baecd`, `bcaed`, `cabed` |
| an order, its inverse, and both backwards | `bdeac`, `cdaeb`, `ceabd`, `daebc` |

```lean
theorem five_shared : Only 5 5 5 survivors
theorem exactly (hr : r ∈ orders) : Has r ↔ r ∈ survivors
```

**No order is open.** The kernel refutes one order of each of the 40 other classes (`searched_none`), and each of these refutations is needed (`needs_refutation`). `seven` is the use for seven fields: if just two absent lists lack a field, and both have the same five fields, then one is one of the 14 in the names of the other, and they differ.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. Exchange, fixed points, and equal lists

If `p` and `q` have the same fields, `label p q` gives for each place of `q` the place in `p`. So it is a permutation.

* **Exchange is inversion** (`exchange`): `label p q` has `j` at place `i` if and only if `label q p` has `i` at place `j`. This is proved for lists of any length over any type. `inverse_right` checks for the 120 orders that both products give every place back.
* **Fixed points.** 26 of the 120 orders are their own inverse. So exchange leaves (120 + 26) / 2 = 73 classes. Reading backwards alone leaves 64, and both together 45 (`counted`). Among the 14 orders six are their own inverse.
* **The same fields and the same list are two things.** `same_word`: the label is `0, 1, 2, 3, 4` if and only if `p = q`. This order is among the refuted ones, so `words_differ` says `p ≠ q`. Other orders of the same fields are possible.
* **The two lists stay different without any one field** (`never_thrice`). So no shorter list comes from three tails. This says that 17 of the 120 orders can't be, and I know it only from the search.

## 3. Other names for the fields

`moved`: if the fields get other names, the table lacks the lists with these names, and the order of `q` in `p` stays. The test uses a permutation that moves five of the six fields, also the field that both lists lack: `0 → 3 → 5 → 0`, and `1` and `4` change places.

* `moved_table`: a table lacks just `3, 4, 2, 5, 1` and `4, 3, 5, 1, 2`, and the order is `1, 0, 3, 4, 2`, as before.
* `moved_refuted`: no table lacks just `3, 4, 2, 5, 1` and `3, 4, 2, 1, 5`.

## 4. The tables and the searches

**Tables.** Five tables with 328 words each are in the file as numbers, and the kernel checks each against its definition (`models_good`, 12 seconds). `Has.turn` gives the other nine orders, read backwards, with the lists exchanged, or both.

**Searches.** I used step REP194's search in which cases share lessons, without any change to it: its theorem `teach_sound` holds for any fixed list. Here this list is `0, 1, 2, 3, 4`. Only one change of names keeps it: all tails are read backwards, and `x` becomes `4 - x` (`lacks_flip`).

| | |
| --- | --- |
| Lessons | 31,717, none longer than 5,880 steps |
| Steps | 2,145,064 |
| Certificates as text | 6.3 MB, six bits for each character |
| Search program | 8 minutes, one core |
| Kernel | about 17 minutes in all, one core; 139 theorems of about 7 seconds each, two to three minutes for a module |
| Memory | about 4 GB for one module |

**No cutoff counts as an answer.** The program has no limit on its search, and nothing relies on it. A SAT solver (CaDiCaL) gave the same division into 5 and 40 classes beforehand, and no proof uses this.

**Cost for the weekly second kernel.** No theorem takes Lean's kernel more than 12 seconds. I haven't run the weekly job's second kernel on these modules, since it isn't installed here. The theorems are as long as those of step REP194, and the modules run two at a time by their imports, as there.

## 5. Controls

| Theorem | What it shows |
| --- | --- |
| `needs_refutation` | Without any one of the 40 searches, orders stay open. |
| `not_covered` | The group isn't covered if any one of the 14 orders is left out of the list. |
| `split` | 14 orders are possible. The 40 searched orders are of different classes, and none of these has a possible order. |
| `five_fields` | **With five fields the result is false.** A table for five fields lacks just `0, 1, 2, 3, 4` and `0, 4, 3, 2, 1`. |
| `wrong_step` | A certificate without any one of its steps is refused. |
| `wrong_list` | A lesson is refused if the possible order `0, 2, 1, 4, 3` is added to its lists, or if its words are left out. |

## 6. What is open

**First unmet obligation:** the effect for seven fields. The digest of this round counts 36 pattern classes that reach this case, out of the 450 that are left. Which of them go needs the join with steps REP205 and REP206, and that is for a later step. The bounds for seven fields stay as they are.

The result is proved by search. I have no proof by hand that explains why just these 14 orders are possible.

I propose no change to the library, and there is no decision for Tim.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail` (4,388 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 121,815 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```sh
lake build Cleap.Tests.REP207Five        # with the certificates
rustc --edition 2021 -O -C target-cpu=native -o /tmp/search207 scripts/rep207/search.rs
ulimit -s unlimited
/tmp/search207 1000 70 2 4 2 2 0 1 < scripts/rep207/lists.txt > lessons.txt    # 8 minutes
python3 scripts/rep207/write.py lessons.txt                                    # writes the modules
```

The modules are registered as examples, by their own entry files. No library module, command, setting or CI file changed.
