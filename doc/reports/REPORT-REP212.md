# Report: step REP212 (a program with step REP199's balanced tree)

1 January 2027 · Claude for Timothy Barbour · Brief REP212 of the work packages after #1635 (`TASK-LEAN-AFTER-1635.md`, #1702) · Base `b89a8f2a82032568907d006db9ce221a1d32dafa` (`main` with #1700), which has [REP189](REPORT-REP189.md) and [REP199](REPORT-REP199.md) · Lean 4.36.0 · New modules `Cleap/Bridge/REP212Mirror.lean`, `REP212Client.lean`, `REP212Balance.lean` · Tests `Cleap/Tests/REP212Three.lean` · Trace [REP212](../trace/REP212.md)

## 1. Answer

**Yes, a client can realise it.** A program with three shared bits has an environment with a balanced tree of one piece, where one run of `x₂` waits inside its part (`client`). It uses step REP199's own tables and piece. So that step's example isn't an accident of environments that no program makes, and **no condition that holds for all programs can exclude it**.

This doesn't show that nine tests fail. In the same environment nine tests tell the two pieces apart (`apart`, section 5).

**Axioms.** `propext` and `Quot.sound` at most, pinned. No premise is left open.

## 2. The programs

A program of this fragment is `prog₃ M t q`, for any three finite trees of tosses:

```
let n := toss as M does; let t := toss as t does; let q := toss as q does
x₁ = if t then (if n then q else q) else (if n then false else false)
x₂ = if n then (if t then false else false) else (if t then q else false)
```

The bit `n` is true at the ends of `M` that have a mark, and `t` says whether its run waits. Each of the three bits is computed at its first use, once. Both fields always give `false`.

* `x₁` reads `t`, then `n`, then `q` if `t` says so.
* `x₂` reads `n`, then `t`, then `q` if `t` says so. But if `n` is true it leaves `q` alone, and that run waits.

All tosses are at one place in the source. This is allowed in the language of step C6, and REP199's trees don't say where a toss is.

## 3. The proof

* **`three_sees`**: the tree of each field, at each of three stages, is what the runtime's reading does. It is proved by induction on the trees, for trees of any size. No tree with thousands of ends is computed.
* **`three_mirror`**: so the fields of the program are step REP199's `world`, with `x₂` as `runs₃` and `x₁` as the piece behind the part. Each choice then has the place 0. `Mirror` says that two environments are read with the same choices, values and later states.
* **`InnerRun.mirror`**: all premises of step REP189's `held_unbalanced` but `Edged`, and the balance, go from one environment to a mirror of it.
* **The equation.** For these environments both ways to read `x₁` weigh the same for any three trees (`same₃`). REP199's first equation is no condition any more. Its second one becomes `Even₃`. Write `s` for the ends of the piece, `a` for those that stop, `c` for those that ask, `π` for the one with the mark, `κ` for the run that waits:

> `π (t s - 1 + κ c (q - 1)) = a κ (q - 1) (a - π)`

* **`client_of_tables`**: two tables and a piece that satisfy it give a program. REP199's tables do, with the mark at the end behind four sides 0 and two sides 1. That is the place at which REP199 had put the part.

| | Ends |
| --- | ---: |
| The piece `M` | 9 |
| The part `t` | 1,849 |
| The rest `q` | 417 |

The numbers are proved for `t` and `q`. I didn't count the runs of `x₂` in Lean. By the formula they are the 19,969 of step REP199.

## 4. What holds for every program of the fragment

| Necessary condition | Lean |
| --- | --- |
| Each choice has a place in the source, here the place 0 | `three_labelled` |
| So REP199's trees as written, whose choices have no place, mirror none of these programs. They do once each choice has a place | `no_place`, `three_mirror` |
| Both orders of the two fields weigh the same when all is opened | `same₃` |
| A balanced tree of one piece has its run inside each part that fits, never at an edge | `edge`, by step REP189 |

The first two rows are about names only. I looked for a condition on the shape that would exclude the balanced tree, and there is none for this fragment, since the example is in it.

## 5. Balance isn't the same as agreement

`apart` has both in one environment, for the program of `client`. The first piece ends after `x₂`. The second one goes on with the nine ends of `M`.

* Behind a part of the runs of `x₂` the second piece shows the balanced tree, where the first one ends.
* Yet the two don't agree on nine tests. The test `x₂, x₁, y` already tells them apart (`told_apart`, for any environment with one value for each field and any piece with two ends or more).

So balance is a condition on one tree at one place. Weights can't refute it, but that doesn't give two pieces that nine tests confuse.

## 6. Controls

| Control | Lean |
| --- | --- |
| A small program, with two ends, two runs and two rests: the kernel computes the runtime's reading of both fields, and it is what the theorem says | `small_reads` |
| Its tree goes on from the start and is held, but its run is at an edge, and the tree isn't balanced | `control` |
| An environment whose first choice has no place mirrors no program of the fragment | `unplaced`, `no_place` |

## 7. What is not met

**First unmet obligation**: two pieces that agree on nine tests in this program's environment and differ in the tenth, or a proof that there are none. Weights can't decide it there (REP199, `no_weights`).

Also open:

* a smaller program of this kind. The equation is linear in `t` and `q` for a given piece, as in REP199, and I didn't search again;
* several runs that wait;
* fields that show both values.

## 8. For the next round

* Look for the two pieces in `prog₃` environments. They are programs, and every tree in them is given by three trees of tosses.
* `three_sees` gives the reading of a field without computing it. The same proof would do for other small fragments.

## 9. Cost and how to reproduce

| | Time | Memory |
| --- | ---: | ---: |
| `REP212Mirror` | 1 s | 0.8 GB |
| `REP212Client` | 3 s | 0.9 GB |
| `REP212Balance` | 3 s | 0.9 GB |
| `REP212Three` | 6 s | 2.4 GB |

No proof takes more than 5.5 s. The second kernel checks these modules with the others each week. I have not timed it apart.

```
lake build Cleap.Tests.REP212Three
```

An importing example is `Cleap/Tests/REP212Three.lean`, which uses REP199's tables and the three new modules.
