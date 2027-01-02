# Report: step REP217 (four surviving local tables)

2 January 2027 · Claude for Timothy Barbour · Brief REP217 of the work packages after #1702 (`TASK-LEAN-AFTER-1702.md`, #1763) · Base `06c2d513` (`main` with #1765) · Lean 4.36.0 · New modules `Cleap/Bridge/REP217Known.lean`, `REP217Order.lean` · Tests `Cleap/Tests/REP217Check.lean`, `REP217Search0` to `9`, `REP217End0` and `1`, `REP217Kinds`, `REP217Names`, `REP217Seven`, `REP217Controls` · Programs `scripts/rep217/` · Trace [REP217](../trace/REP217.md)

## 1. Answer

**Class F is excluded in Lean.** No table for seven fields lacks just four lists with the fields `456`, `23456`, `1236` and `01456`, whatever their orders and the names of the fields are (`no_table`, `example_class`). This is the class with 24 patterns. No premise is left open.

The note's numbers are right. Of the 2,160 types of the face without field 0, four have a table, one each, with 329 tails. The note then joins two more faces and adds a last one. **The proof needs no join of the two faces.** The tails of the first face are known words for every other one, and with them a single further face is enough each time:

| Lists, with the names of section 2 | The face that has no table with the known tails |
| --- | --- |
| `012`, `01234`, `5243` | the one that lacks just `5243` |
| `012`, `21034`, `4305` | the one that lacks just `4305` |
| `012`, `34120`, `0435` | the one without `4`, for all 16 orders of the fourth list |
| `012`, `34120`, `0354` | the one without `3` for 15 of the 16 orders, and the one without `4` for the last, `65120` |

The bounds stay at 6,400 to 6,427, since other classes are open.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The proof

The short list is `p = 0 1 2`. The list `r` with the fields of `p` and two more gets the names `3` and `4` for these, in its order. The list `q` has one field of `p`, and `3`, `4`, `5`. The fourth list `s` has the fields of `p`, and `5`, `6`.

1. **Two faces with two lists** (`placed_both`). The face without `5` lacks just `p` and `r`, and the face without `3` just `p` and `s`. Step REP194's theorem leaves 8 orders of `r` and 16 of `s`. So the 2,160 types are 288, or 576 if reading backwards doesn't count as the same (`choices`). `names_ok₁` and `names_ok₂` check the names for every order of all four lists.
2. **The face without `6`** lacks just `p`, `r` and `q`. For 284 of the 288 types a certificate for step REP203's search refutes it. `each` checks that every choice is one of these, perhaps read backwards, or one of the last four.
3. **The last four**, and these read backwards, have an `Ending` each, or two. Its first certificate proves that every table of this face has 65 or 66 given words. The others refute another face that has these words. So no proof depends on how many tables there are.
4. `no_order` brings the theorem from one order of the lists and fields to all.

**What is new for other steps**: `Full.Known.finds`, a search from known words (`none_sound`) and for words (`has_sound`). Step REP203 named the first as what its six open classes need (its report, section 7).

## 3. Controls

| Control | Lean |
| --- | --- |
| The four tables, with 329 tails each; they and their mirror images are just the choices with endings | `possible`, `the_four` |
| **Without the last face the first row stays**: tables without `6`, without `3` and without `4`, with 329, 328 and 328 tails, agree on all common words | `without_last` |
| The last row, and it read backwards, needs two faces | `two_ways` |
| A certificate proves nothing for `q` read backwards, nor with one step less | `other_lists`, `lost_step` |
| It doesn't refute the other face from the empty word alone | `no_words` |
| A word that the table lacks isn't proved | `lost_word` |
| Without the first of the 284 certificates its choice stays | `one_less` |
| The class has 24 patterns, one for each order of the lists | `patterns` |

## 4. What is proved, evaluated or estimated

* **Proved in Lean**: everything in sections 1 to 3, except for the number 2,160.
* **Evaluated by program**: `scripts/rep217/check.py` uses a SAT solver and none of the certificates or step REP194's rule. It goes through all 2,160 types and finds the same four, with one table each. It counts the tails that serve each demand of every table again. It also confirms the note's joined pairs: two orders of `s` for each of the first two rows, and none for the others.
* **Not estimated**: nothing.

## 5. What is open

**First unmet obligation**: none for class F. Of the eight classes in the note, A to E, G and H are other packages.

I propose no change to the library, and there is no decision for Tim.

## 6. Cost and how to reproduce

| | Steps | Time | Memory |
| --- | ---: | ---: | ---: |
| The ten search modules | 1,565,503 | about 20 minutes, or 10 with two at once | 4.2 GB for one |
| The two modules of endings | 135,000 | about 4 minutes | |
| `REP217Names`, `REP217Seven`, `REP217Controls` | | 25 s, 17 s and 74 s | 3.4 GB at most |
| The longest proof by the kernel | | 15 to 18 s | |

The certificates are 5 MB of text. The second kernel isn't installed here, so I haven't timed it. The proofs are as long as those of step REP203, which the weekly job takes one by one.

```sh
lake build Cleap.Tests.REP217Controls
python3 scripts/rep217/check.py                                     # needs python-sat; about ten minutes
rustc --edition 2021 -O -C target-cpu=native -o /tmp/search203 scripts/rep203/search.rs
rustc --edition 2021 -O -C target-cpu=native -o /tmp/search217 scripts/rep217/search.rs
python3 scripts/rep217/write.py --lines > lines.txt
ulimit -s unlimited
for half in 20 50 110; do /tmp/search203 $half < lines.txt > c$half.txt; done     # about ten minutes each
python3 scripts/rep217/write.py /tmp/search217 c20.txt c50.txt c110.txt           # writes the modules, ten minutes
```

Nothing in Lean relies on these programs. The modules are registered as examples, by their own entry files. No library module, command, setting or CI file changed.
