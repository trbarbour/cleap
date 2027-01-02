# Report: step REP204 (the other classes with two common fields, by program)

1 January 2027 · Claude for Timothy Barbour · Brief REP204 of the work packages after #1635 (`TASK-LEAN-AFTER-1635.md`, #1702) · Base `f4e43c6e3a27669934d6d74802842c3480a4c624` (`main` with #1732), which has [REP196](REPORT-REP196.md), [REP197A](REPORT-REP197A.md) and REP212 · No Lean module · Programs `scripts/rep204/` · Trace [REP204](../trace/REP204.md)

## 1. Answer

**By program, none of the 230 other classes with two common fields has a table for seven fields** (3,139 patterns, 721,710 choices). No search was stopped, so no choice is open.

This isn't a proof. The kernel has checked none of these refutations, and this report claims no global exclusion. The bounds stay at 6,400 to 6,427.

With the eleven classes of step REP196, all 241 classes with two common fields are now negative by program. If that holds, 84 of step REP197A's 325 classes are left, with 1,157 patterns. Step REP203's five shapes exclude five of these in Lean, with 38 patterns, which leaves 79 classes with 1,119 patterns. All of them have one common field or none, so the two tight faces of this step don't exist there.

## 2. What was searched

**The inventory agrees with the brief**, and was checked before any search. `--list` stops if one of these numbers differs.

| | Patterns | Classes |
| --- | ---: | ---: |
| Left by step REP197A | 4,393 | 325 |
| With two fields or more in all four lists | 3,236 | 241 |
| The eleven named classes of step REP196 | 97 | 11 |
| **Searched here** | **3,139** | **230** |

A *choice* is one of the 54 ways to put two tight faces together (step REP196), with one way to name the other five fields of the class. The tails that lack one of the two common fields are then known.

There are two searches, and they say different things:

| Search | What a negative answer says | What a positive answer says |
| --- | --- | --- |
| Faces (`--shard`), as in step REP196 | one face fits no table for six fields, so the choice is out | each face has a table alone. They need not fit together |
| Whole table (`--whole`), new | no table for seven fields, so the choice is out | there is a table, with 1,961 tails |

The second excludes at least as much as the first. It is also faster, since one solver serves all 54 ways of a choice of names.

## 3. Results

**Whole tables: all 230 classes.**

| Common fields | Classes | Patterns | Choices | Choices left | Time |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 113 | 1,624 | 313,740 | 0 | 2.0 h |
| 3 | 117 | 1,515 | 407,970 | 0 | 3.7 h |
| **Together** | **230** | **3,139** | **721,710** | **0** | **5.7 h** |

No search reached the limit of 2,000,000 conflicts.

**Faces alone: 85 classes.** I stopped this search when the other one turned out to be stronger and faster. 83 classes (895 patterns) have no choice left. Two have one each, where every face has a table:

| Class | Patterns | Way | The four lists | As a whole |
| --- | ---: | ---: | --- | --- |
| `012456`, `23456`, `23456`, `3456` | 12 | 0 | `012gh`, `012gh`, `01gh`, `0234gh` | no table |
| `01356`, `12456`, `23456`, `3456` | 24 | 20 | `024gh`, `034gh`, `03gh`, `123gh` | no table |

So **agreement face by face isn't enough**: these two choices pass step REP196's test, and still have no table. Step REP196's own classes don't show this, because none of their choices passed the faces.

## 4. Controls

| Control | Result |
| --- | --- |
| An earlier negative class, `156`, `256`, `356`, `456` | 270 choices, none left, as in step REP196 |
| `01256`, `01256`, `3456`, `3456` | 540 choices, none left, as in step REP196 |
| `1256`, `1256`, `3456`, `3456` without symmetry: 172 ways, 120 names | 20,640 choices, none left |
| A table for six fields that is there | found again from its 114 known tails |
| The same with any one known tail less | rejected, 114 times |
| Every face that was found, 1,869 of them | right, by plain counting without a solver |
| The two choices of section 3 | no table, by the second program |
| 690 choices, three of each class | the same answers by the second program |

The second program, `again.py`, has another encoding and another solver. It shares only the known tails and the names of the lists with the first. Its own control accepts a table for six fields and rejects it with a tail less, with other lists, and with a known tail less.

## 5. What is proved, evaluated or estimated

* **Proved in Lean, by earlier steps**: that the two faces are tight, and that step REP197A's patterns are all that is left. Step REP203 proves the 172 ways and their 54 orbits.
* **Evaluated by program only**: all results of this report.
* **Not shown**: a positive control for seven fields. No table with 1,961 tails is known, so the accepted instance has six.

## 6. What is not met

**First unmet obligation**: evidence for one of these refutations that the kernel can check. In the whole-table search, the two faces settle 3,588 of the 13,700 orders first, 587 of them tails. So its proofs may be short. I haven't measured them.

The next class of questions is the 84 classes with one common field or none. With one, a single tight face is known, and the same whole-table search could start from it. I haven't tried it.

## 7. Cost and how to reproduce

About 5.7 hours of processor time for the whole tables on a shared machine with four cores, up to 1.3 GB seen for each process. The answers are not in the repository. They take less than an hour and a half to find again with four processes.

```
lake env lean scripts/rep186/tables.lean | python3 scripts/rep204/run.py DIR --list
python3 scripts/rep204/run.py DIR --whole 0/4      # and 1/4, 2/4, 3/4; each goes on where it stopped
python3 scripts/rep204/run.py DIR --shard 0/2      # the faces
python3 scripts/rep204/run.py DIR --report
python3 scripts/rep204/run.py DIR --control
python3 scripts/rep204/again.py DIR --tables
python3 scripts/rep204/again.py DIR --left
python3 scripts/rep204/again.py DIR --sample 3
```

Needs `python-sat`. `DIR/whole-*.jsonl` has one line for each class: its choices, those left with their tails, the stopped searches and the time. `DIR/faces-*.jsonl` has every face with its tails.
