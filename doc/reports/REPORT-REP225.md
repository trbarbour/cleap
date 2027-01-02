# Report: step REP225 (two pieces that nine tests confuse, in programs with three shared bits)

2 January 2027 · Claude for Timothy Barbour · Brief REP225 of the work packages after #1702 (`TASK-LEAN-AFTER-1702.md`, #1763) · Base `ab819a023895d5cc5451345a831ba019b23b910b` (`main` with #1761), which has [REP212](REPORT-REP212.md) · Lean 4.36.0 · New module `Cleap/Bridge/REP225Two.lean` · Test `Cleap/Tests/REP225Small.lean` · Programs `scripts/rep225/pairs.py`, `scripts/rep225/brute.py` · Trace [REP225](../trace/REP225.md)

## 1. Answer

**I found no pair, and Lean now says what a pair would need** (`pair_needs`). Take two pieces of any size in the environment of any program `prog₃ M t q` of step REP212. If they agree on the nine tests and differ in `y` or `2y`, then all of this holds:

1. they differ in `y` already;
2. their own trees are the same, with the same results at the ends;
3. that own tree has two ends or more;
4. the rest `q` has two runs or more, some end of `M` has the mark, and some run of `t` waits, but not every end has the mark with every run waiting;
5. `x₂` has four runs or more.

**Small programs have no pair** (`none_small`). If `M` and `t` have at most two ends each and `q` at most four, nine tests give `y` and `2y`, for two pieces of any size. The kernel checks this.

A solver finds no pair in larger programs, with a bound on the pieces (section 4). That is no proof, and the general question stays open.

**Axioms.** `propext` and `Quot.sound` at most, pinned. No premise is left open.

## 2. Three things that are not the same

| | What it says | Where |
| --- | --- | --- |
| **Balance** | One tree at one place can't be refuted by weights | REP212, `InnerRun` |
| **The same own tree** | With both fields known, the two pieces toss and give alike | here, `form` |
| **Agreement in a test** | A client who makes this test sees the same | `seen`, `Same` |

* Balance doesn't give agreement: REP212's `apart`. Here its two pieces are told apart by their own trees alone, in every program of the fragment, balanced or not (`apart_forms`).
* Agreement on nine tests gives the same own tree (`same_form`).
* The same own tree doesn't give agreement: `edge` in section 5.

## 3. The proofs

* **`gives_of_y`**, for any environment: pieces that agree on the nine tests and in `y` agree in `2y`. Where a piece ends and the other goes on, `y` differs. So if `y` agrees there is no such place, and then step REP113's comparison after `x₂` goes through.
* **`same_form`**. The test `x₂, x₁, y` runs each piece where both fields are known. There it shows the piece's own tree.
* **`one_end`**. Say the own tree is a single end. Then a piece makes no choice of its own, and a second run of it after the first has no choice left at all. So `yy` shows the same tree as `y`, and the nine tests have `yy`.
* **`pair_mixed`**. If a condition of points 4 and 5 fails, either all runs of `x₂` leave equally many runs of `x₁`, or `x₂` has at most three runs. Steps REP103 and REP113 settle both cases. The reading of the two fields is REP212's `three_sees`, so no tree is computed.
* **`settled`**. Each small program satisfies the condition of one of the steps REP103, REP113, REP164 and REP177. `mem_shapes` proves that the list of trees up to a size misses none, and `bare_prog` that the places of the choices in `M`, `t` and `q` don't matter.

`Settled.same` gives the same for two pieces that are programs, and so for what a client of them observes.

## 4. Search bounds

Sizes are numbers of ends, at most. Programs with the same trees of both fields are counted once in the solver's rows.

| `M`, `t`, `q` | Programs | Pieces | A pair | By |
| --- | ---: | --- | ---: | --- |
| 2, 2, 4 | all 324 forms | of any size | none | **Lean** |
| 2, 2, 2 | 72 | all 5,835 with at most 4 ends | none | `brute.py` |
| 2, 2, 3 | 144 | all 434 with at most 3 ends | none | `brute.py` |
| 2, 2, 2 | 23, 12 of them uneven | up to 5 tosses on a way | none | `pairs.py` |
| 3, 3, 2 | 391, 306 of them uneven | up to 3 tosses on a way | none | `pairs.py` |
| 3, 3, 3 | 1,159, 922 of them uneven | up to 2 tosses on a way | none | `pairs.py` |

The even programs are left to Lean (`gives_even`, for pieces of any size). No search stopped early.

**What the programs leave out.** Both ignore what the pieces give at their ends, so they ask for less than nine tests do, and `none` holds for all results. `brute.py` shares no code with `pairs.py`: it reads the fields as the text of the program says, and compares all small pieces directly. Without the test `yy` both find pairs, so they can find one: `pairs.py` in each of the 12 uneven programs of size 2, 2, 2, and `brute.py` in 66 of the 72 programs.

## 5. Controls

| Control | Result | Lean |
| --- | --- | --- |
| REP212's two pieces | told apart, since their own trees differ | `apart_forms` |
| A genuinely identical pair: a toss after `x₂`, and the same with `x₂` read twice | the two are different pieces, and no list of tests tells them apart, in any environment | `identical` |
| The edge: two pieces with one end, `.` and `x₁.`, in a program that meets points 4 and 5 | they agree in eight of the nine tests, and differ in `yy`, `y` and `2y` | `mix`, `edge` |

So point 3 rests on the test `yy`: without it the pair at the edge would count.

## 6. What is not met

**First unmet obligation**: a pair, or a proof that there is none, for programs with more than two, two and four ends. The conditions of section 1 hold there for very many programs. In REP212's `client` weights can't decide it, and these conditions don't exclude it either.

## 7. For the next round

* A pair must differ in `y`, so a search needs to look for a difference in one test only.
* The own tree is known to be common. So the two pieces differ only in where they read `x₁` and `x₂`, and a search can fix the own tree first.

## 8. Cost and how to reproduce

| | Time | Memory |
| --- | ---: | ---: |
| `REP225Two` | 3 s | 0.8 GB |
| `REP225Small` | 50 s | 3.0 GB |
| `pairs.py 3 3 2 3` | 102 s of processor time | |
| `pairs.py 3 3 3 2` | 55 s of processor time | |
| `brute.py 2 2 2 4` | 67 s | |

The longest proof takes about 13 s.

```
lake build Cleap.Tests.REP225Small
python3 scripts/rep225/pairs.py 3 3 2 3
python3 scripts/rep225/pairs.py 2 2 2 3 --without-yy
python3 scripts/rep225/brute.py 2 2 2 4
```

`pairs.py` needs `python-sat`. An importing example is `Cleap/Tests/REP225Small.lean`.
