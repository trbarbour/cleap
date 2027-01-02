# Report: step REP215 (two copies inside four)

2 January 2027 · Claude for Timothy Barbour · Brief REP215 of the work packages after #1702 (`TASK-LEAN-AFTER-1702.md`, #1763) · Base: step REP214 (#1776) · Lean 4.36.0 · New module `Cleap/Bridge/REP215Named.lean` · Tests `Cleap/Tests/REP215SearchA.lean`, `REP215SearchB`, `REP215Seven` · Programs `scripts/rep215/` · Trace [REP215](../trace/REP215.md)

## 1. Answer

**Class D is excluded in Lean, twice.** No table for seven fields lacks just four lists with the fields `0126`, `3456`, `456` and `456`, in any orders and with any names. `by_inside` proves it from the face without field `0`, and `by_shared` from the face without field `3`. No premise is left open.

| Face without | Lists left | Choices | Classes | Steps in the kernel | Classes of patterns it excludes |
| --- | --- | ---: | ---: | ---: | ---: |
| `0` | `3456`, `456`, `456` | 144 | 42 | 48,494, and two direct counts | 6, with 66 patterns |
| `3` | `0126`, `456`, `456` | 72 | 24 | 47,272 | 1, with 12 patterns |

The note's 42 and 24 are right. The brief prefers the smaller certificate. They are equally large, so I proved both. **The test with 42 is the more useful one**: it excludes class D and also every class with `3456`, `456`, `456` and a fourth list `1256`, `2456`, `01256`, `12456` or `012456` (`more_inside`). Step REP203 already excludes the first of these.

By program, 4,146 patterns in 292 classes are left of the 4,200 in 297 after step REP214. The bounds stay at 6,400 to 6,427, since other classes are open.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. What needed care

* **The shared field.** In the second test the two short lists share one field with the longer one, and the other three are new. Step REP203's enumeration allows one new field. `never_named` first lists all orders, with the shared field at each of its four places, and then gives the fields their names. So no order is lost by renaming. Of the 24 classes 10 have it first, 10 second, 2 third and 2 last (`places_`). Reading backwards exchanges the ends.
* **The same list twice.** In 12 of the 42 classes the two short lists are the same word, and in 6 of the 24 (`equal_lists`). For two of the 42 step REP203's check gives no answer. They are `0123` with `012` twice, and with `013` twice. All three lists serve one demand there, which then needs four words, and the check counts up to three. `crowded_sound` counts directly: only three words are left for this demand.
* **Agreement.** Each test says yes for each of the 12 patterns (`agree`). The two proofs share no certificate.

Step REP214's `reversed` and `count_le` would leave fewer classes in both tests. I didn't use them for the certificates, since the classes they remove cost few steps.

## 3. Controls

| Control | Lean |
| --- | --- |
| **With five fields four of the 42 orders have a table**, each with 68 tails; in each the two short lists are each other's reverse | `possible`, `among_` |
| So the first test is false for five fields | `not_five` |
| Without the first or the last certificate some choice is left | `one_less`, `one_lessB` |
| A certificate refutes no other order, and nothing with a step gone | `other_lists`, `lost_step` |

## 4. What is proved, evaluated or estimated

* **Proved in Lean**: everything in sections 1 to 3, except for the counts after step REP214.
* **Evaluated by program**: the counts of patterns and classes. A SAT solver also finds no table for six fields with any of the 66 orders, and tables for the same four orders with four fields (19 tails) and five (68).
* **Not estimated**: nothing.

## 5. What is open

**First unmet obligation**: none for class D. I propose no change to the library, and there is no decision for Tim.

## 6. Cost and how to reproduce

| | Time | Memory |
| --- | ---: | ---: |
| `REP215SearchA` | 56 s | 4.1 GB |
| `REP215SearchB` | 48 s | 3.9 GB |
| `REP215Seven` | 62 s | 3.9 GB |
| The longest proof by the kernel | 20 s | |

The second kernel isn't installed here, so I haven't timed it.

```sh
lake build Cleap.Tests.REP215Seven
lake env lean scripts/rep186/tables.lean > tables.txt
python3 scripts/rep215/patterns.py tables.txt             # a quarter of a minute
python3 scripts/rep215/patterns.py --small                # needs python-sat; ten seconds
rustc --edition 2021 -O -C target-cpu=native -o /tmp/search203 scripts/rep203/search.rs
python3 scripts/rep215/certificates.py --lines > lines.txt
ulimit -s unlimited
for half in 15 25 50 100 200; do /tmp/search203 $half < lines.txt > c$half.txt; done      # 20 seconds each
python3 scripts/rep215/certificates.py c*.txt             # writes the two modules
```

Nothing in Lean relies on these programs. The modules are registered as examples, by their own entry files. No library module, command, setting or CI file changed.
