# Report: step REP221 (a rejection from two faces)

2 January 2027 · Claude for Timothy Barbour · Brief REP221 of the work packages after #1702 (`TASK-LEAN-AFTER-1702.md`, #1763) · Base `ab819a023895d5cc5451345a831ba019b23b910b` (`main` with #1761) · Lean 4.36.0 · New module `Cleap/Bridge/REP221Known.lean` · Tests `Cleap/Tests/REP221Data.lean`, `REP221Whole.lean`, `REP221Faces.lean` · Programs `scripts/rep221/` · Trace [REP221](../trace/REP221.md)

## 1. Answer

**One choice whose seven faces are all possible alone has no table for seven fields, and Lean proves it** (`rejected`, `faces_pass`). It is one of the two choices that step REP204 found to pass every test of single faces. No whole-table certificate is needed: **two faces are enough, because they demand different orders of the same absent list**.

The proof has 166 certificates with 10,501 steps together, and the kernel checks them in about 20 seconds. Step REP203 needed 1.2 million steps for its eleven classes.

**Axioms.** `propext` and `Quot.sound` at most, pinned. No premise is left open for this choice. The bounds stay at 6,400 to 6,427, since this is one choice of one class.

## 2. The choice

The fields are `0` to `6`, in the order of their pairs. The four absent lists have the fields `01246`, `01256`, `0125` and `12345`, each in an unknown order. `1` and `2` are in all four. So the faces without `1` and without `2` lack no list, and each is one of six known tables. In this choice both are the same one, with the other field in second place (`side`; `is_one` says that this is one of step REP203's 172 ways). In step REP204's words it is way 20 of the class `01356 12456 23456 3456`.

Each other face knows its tails without `1` or `2` from the two tight faces. What is open is only its tails with both.

| Face without | Lists that it lacks | Possible orders, by program |
| --- | --- | --- |
| `1`, `2` | none | the face is given |
| `3` | `01246`, `01256`, `0125` | 2 tables |
| `4` | `01256`, `0125` | 4 tables |
| `5` | `01246` | 10 tables, 8 orders |
| **`0`** | `12345` | `45123` or `45213` |
| **`6`** | `0125`, `12345` | `12345` in the order `54321` or `54312`, each with one order of `0125` |

`faces_pass` has one table for each face, checked in the kernel. The last two rows contradict each other.

## 3. The rejection

1. **Known tails** (`has_sound`, `known`). The tight faces give 114 tails of the face without `0`, and 114 of the one without `6`.
2. **The search starts from them** (`REP221Known`). Step REP203's search starts with the empty word. `into` first adds the known words, and the rest is the same. `refutes_sound` holds for any setup, with at most two absent lists for one demand.
3. **Without `0`**: 118 of the 120 orders of `12345` are refuted, with 9,249 steps.
4. **Without `6`**: each of the two orders that are left is refuted with all 24 orders of `0125`. These are 48 certificates with 1,252 steps.
5. **`two_faces`** joins them. It speaks of any absent lists, as long as only one with the fields `12345` lacks `0`, and only that one and one with `0125` lack `6`.

Taking the face with fewer open orders first matters: the face without `6` alone would need about 47,700 steps for 2,878 pairs of orders.

## 4. Coverage

| What | Number | Covered |
| --- | ---: | --- |
| Orders of `12345` | 120 | all (`covers`) |
| Orders of `0125`, for the two that step 3 leaves | 24 each | all (`covers`) |
| Orders of all four lists of this choice | 120 · 120 · 24 · 120 = 41,472,000 | all: `rejected` takes any orders, and the two other lists play no part |
| Choices of this class | 6,480, by step REP204's program | **one** in Lean |

So this isn't a proof for the class. The other 6,479 choices are excluded by program only, and most of them already fail at one face. Exchanging `1` and `2`, or reading backwards, turns this choice into others; I haven't written these turns in Lean.

## 5. Controls

| Control | Lean |
| --- | --- |
| A face for six fields that is accepted: for the order `45123` no certificate at all passes the test | `seen_face` |
| An omitted assumption: if only one of the two tight faces is used for the face without `0`, then `54321` or `54312` is good for both faces, so the contradiction is gone | `loose_right` |
| The five tables, and the tight ones, are whole tables that lack just the lists they should | `right_faces`, `right_tight` |

The other omission doesn't help: if only one tight face is used for the face without `6`, its contradiction with the other face stays. This is by program.

## 6. What is proved, evaluated or estimated

* **Proved in Lean**: the rejection of this choice, the five tables and the two tight ones, the coverage, and the controls of the table above.
* **Evaluated by program**: the numbers of tables in section 2, the 6,480 choices, and the last sentence of section 5. Step REP204's program, with a different encoding, also finds no whole table for this choice.
* **Estimated**: nothing.

**First unmet obligation**: the other choice that step REP204 found (class `012456 23456 23456 3456`, way 0). Each of its faces leaves 2 to 4 tables. No two of them contradict each other through one list as here, as far as I looked, so a proof would compare whole tables of two faces.

**Use for a whole class.** `Known.refutes` is the missing tool that step REP203's report names: a checked search from given tails. Most choices fail at a single face, so for them one call of it is enough.

## 7. Cost and how to reproduce

| Module | Time | Longest proof |
| --- | ---: | ---: |
| `REP221Known` | 2 s | |
| `REP221Data` | 2 s, 41 KB of text | |
| `REP221Whole` | 42 s | 12 s |
| `REP221Faces` | 54 s | 14 s |

The times are with another build running. I have not timed the second kernel.

```
lake build Cleap.Tests.REP221Faces
rustc --edition 2021 -O -o /tmp/search221 scripts/rep221/search.rs
python3 scripts/rep221/write.py /tmp/search221 > /tmp/REP221Data.lean     # 40 s, needs python-sat
```
