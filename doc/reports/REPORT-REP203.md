# Report: step REP203 (eleven negative classes, towards Lean)

1 January 2027 · Claude for Timothy Barbour · Brief REP203 of the work packages after #1635 (`TASK-LEAN-AFTER-1635.md`, #1702) · Base `b89a8f2a82032568907d006db9ce221a1d32dafa` (`main` with #1700), which has [REP196](REPORT-REP196.md) and REP197A · Lean 4.36.0 · New modules `Cleap/Bridge/REP203Full.lean`, `REP203Three.lean` · Tests `Cleap/Tests/REP203Check.lean`, `REP203Search0` to `8`, `REP203Kinds`, `REP203Ways`, `REP203Faces` · Programs `scripts/rep203/` · Trace [REP203](../trace/REP203.md)

## 1. Answer

**Five of the eleven classes are now excluded in Lean, with 46 of their 97 patterns** (`never`, `not_shaped`, `ledger`). The brief asks for one.

Each of the five has a field that one of the four lists lacks, and the face without it lacks just three lists. For each of five shapes of three lists there is no table for six fields at all:

| Shape: the three lists of a face, with `g` and `h` in all | Class of the four lists |
| --- | --- |
| A: `0gh`, `0gh`, `1gh` | `01256`, `356`, `456`, `456` |
| B: `01gh`, `2gh`, `2gh` | `0156`, `2356`, `456`, `456` |
| C: `01gh`, `0gh`, `1gh` | `01256`, `3456`, `356`, `456` |
| D: `01gh`, `01gh`, `2gh` | `01256`, `256`, `3456`, `3456` |
| E: `01gh`, `02gh`, `12gh` | `0156`, `2356`, `2456`, `3456` |

The result is stronger than the brief needs. It doesn't use the tight faces, and it holds wherever a pattern has such a face. **Of the 4,393 patterns that step REP197A leaves, 4,241 are left, in 308 of 325 classes** (counted by program, section 6). Shape A takes 12 patterns in one class, B 36 in four, C 12 in one, D 12 in one, and E 80 in ten.

The other six classes, with 51 patterns, need their two tight faces. They are still negative by program only.

The bounds stay at 6,400 to 6,427.

**Axioms.** `propext` and `Quot.sound` at most, pinned. No premise is left open.

## 2. The ledger

The order is that of step REP196's list. "Program" means that its search left no choice, which isn't a proof.

| Class | Patterns | Status | Evidence | Choices and searches by program |
| --- | ---: | --- | --- | --- |
| `156`, `256`, `356`, `456` | 1 | proved before | step REP196's star | 270, 270 |
| `0156`, `256`, `356`, `456` | 4 | proved before | step REP196's star | 540, 2,700 |
| `01256`, `356`, `456`, `456` | 12 | **proved here** | shape A | 1,080, 4,320 |
| `01256`, `3456`, `356`, `456` | 12 | **proved here** | shape C | 540, 1,620 |
| `0156`, `2356`, `456`, `456` | 6 | **proved here** | shape B | 810, 3,240 |
| `01256`, `256`, `3456`, `3456` | 12 | **proved here** | shape D | 1,620, 3,240 |
| `0156`, `2356`, `2456`, `3456` | 4 | **proved here** | shape E | 540, 1,080 |
| `1256`, `1256`, `3456`, `3456` | 3 | program | needs the tight faces | 810, 821 |
| `01256`, `1256`, `3456`, `3456` | 12 | program | needs the tight faces | 1,620, 1,700 |
| `01256`, `01256`, `3456`, `3456` | 6 | program | needs the tight faces | 540, 2,653 |
| `01256`, `01356`, `23456`, `456` | 12 | program | needs the tight faces | 1,620, 5,940 |
| `01256`, `0156`, `23456`, `3456` | 12 | program | needs the tight faces | 810, 4,006 |
| `01356`, `02456`, `1256`, `3456` | 6 | program | needs the tight faces | 1,620, 3,240 |

`ledger` checks the counts and the reasons of the proved classes in the kernel, over all 15 classes of step REP196. The last two of those have one field in all four lists, and are no part of the brief.

**Why the six need the tight faces.** `ledger.py` looks for a table for each of their faces. Of the seven shapes that these faces have, two have tables with 329 tails. `possible` has both tables in Lean, and so no proof by one face of these shapes can work (`not_never`). The other five are the shapes of section 1.

## 3. The proof

1. **`Full.Any.refutes`** is step REP192's search for any number of absent lists, if at most two of them serve the same demand. Its states, words and steps are that step's. Only the start differs, and `refutes_sound` proves it.
2. **`Three`**: the first list gets the names `0, 1, …`, and the others follow (`to_names`). A refuted choice of orders refutes all its turns: the lists in another order, all tails read backwards, and both (`Refuted.of_turn`).
3. **Certificates**: 1,066 of them, with 1,207,000 steps. Shape A needs 16,000 steps, B 75,000, C 182,000, D 224,000 and E 711,000.
4. **Coverage**: the kernel checks that each choice of orders is a turn of one with a certificate (`covered`, `never_of`).
5. `not_shaped` and `remains` bring this to patterns and to any table with 1,961 tails for seven fields.

## 4. The orbits of the tight faces

The brief asks for them, and a proof for the other six classes would start there. Two fields `a` and `b` are in all four lists, so the faces without `a` and without `b` are tight, and each is one of six known tables (step REP62).

* **`is_way`**: in any such table, the two faces agree on the tails without both fields. So they are one of `ways`.
* **`all_ways`**: there are 172 ways. Each is one of 54 up to exchange of the two fields, reading backwards, and both. This agrees with step REP196's program.
* `backwards`: the six tables read backwards are tables 0, 2, 1, 5, 4 and 3.

## 5. Controls

| Control | Lean |
| --- | --- |
| Without any one of the 54 ways, some way is left | `each_needed` |
| With one word more or less, a face fits no other one | `other_table` |
| Without the first or the last certificate of a shape, some choice of orders is left | `one_less` |
| A certificate refutes neither other lists, nor with one step less | `other_lists`, `lost_step` |
| Two shapes that do have a table | `possible`, `not_never` |

## 6. What is proved, evaluated or estimated

* **Proved in Lean**: the five shapes, the five classes, the 172 ways and their 54 orbits, and what is left as a condition (`remains`).
* **Evaluated by program**: the counts 4,241 and 308, by `count.py`, which reads the rules from Lean and agrees with step REP197A on 4,393 and 325. The six negative classes, by step REP196's search.
* **Not estimated**: the cost of a proof for the other six.

## 7. What is not met

**First unmet obligation**: the six classes above in Lean, first `1256, 1256, 3456, 3456` with 810 choices. Each choice fixes two tight faces by one of the 54 ways, and then needs a certificate for one more face. The search of this step can't use the known tails yet. It would need a start from a given set of them.

Also open: the 297 other classes that are left, which step REP204 searches by program where two fields are common.

## 8. Cost and how to reproduce

| | Time | Memory |
| --- | ---: | ---: |
| The nine search modules together | about 13 minutes | 3.9 GB for one |
| One proof in them | 12 to 17 s | |
| The coverage of a shape | 1 to 8 s | |

The modules import each other in two chains, so that the build runs no more than two at once. No proof takes more than about 20 s, so that the weekly second kernel can check them one by one. I have not timed the second kernel. The certificates are 4 MB of text.

```
lake build Cleap.Tests.REP203Faces Cleap.Tests.REP203Ways
lake env lean scripts/rep186/tables.lean | python3 scripts/rep203/count.py
python3 scripts/rep203/ledger.py
```

`scripts/rep203/search.rs` finds the certificates again and `write.py` writes the modules. Nothing in Lean relies on them. `REP203Faces` is the importing example.
