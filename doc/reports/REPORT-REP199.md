# Report: step REP199 (one run that waits inside a part)

31 December 2026 · Claude for Timothy Barbour · Brief REP199 of the work packages after #1570 (`TASK-LEAN-AFTER-1570.md`, #1635) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` (`main` with #1632), which has [REP164](REPORT-REP164.md), [REP177](REPORT-REP177.md) and [REP189](REPORT-REP189.md) · Lean 4.36.0 · New modules `Cleap/Bridge/REP199Grow.lean`, `Cleap/Bridge/REP199Inner.lean` · Tests `Cleap/Tests/REP199Inner.lean` · Search `scripts/rep199/find.py` · Trace [REP199](../trace/REP199.md)

## 1. Answer

**A balanced held tree exists** (`inner`). In its environment one run of `x₂` waits, strictly inside the part behind which the piece stands. Both sides of step REP177's count are equal for all positive weights of the two sides of a choice.

So there is no proof of the kind that the brief asks for first: **`Edged` can't be left out of step REP189's `held_unbalanced`**. That theorem excludes the two edges, and this example shows that the inside is different.

| | Ends |
| --- | ---: |
| The piece's own tree (seven ends stop, two ask for `x₁`) | 9 |
| What the run that waits leaves | 417 |
| The part of `x₂` | 1,849 |
| All runs of `x₂` | 19,969 |
| The tree of the piece | 17,473 |

**What this means.** Nine tests can't be proved enough for all environments by such weights alone (`no_weights`). It does **not** show that nine tests fail: that would need two pieces that agree on them and differ (section 6).

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The constraints

A way through the whole tree passes a run of the part `t`, then the piece's own choices, then what the run leaves. Write `s` for the ends of the piece, `a` for those that stop, `κ` for the run that waits, `q` for what it leaves, and `π` for the place of the part in `x₂`. All are polynomials in the weights `x` and `y` of the two sides. With `o(t) = t - κ + κ q` for the part when all is opened:

* all runs of `x₂`, opened, weigh `s o(t)`, since both ways to read `x₁` weigh the same (`Suits.whole`);
* the tree of the piece weighs `s (t - κ) + κ (a + (s - a) q)`, and `κ a` of it waits;
* the count is equal (`Suits.count`).

Step REP189 had found by hand what this determines, with `m` for the lowest term of `a`: `π = κ m²`, and

> `(q - 1) ((a / m)² - s κ) = s t - 1`.

## 3. How it was found

For a given piece and a given `κ` this equation is **linear** in `q` and `t`. A polynomial is that of a tree exactly if no place has more choices than ways to it, which is linear too. So `find.py` asks a solver for linear programs in whole numbers, instead of trying trees. It takes 43 seconds.

Step REP189's search stopped at seven runs in the part, and its report said that no hit was no proof. The example has 1,849 runs. I asked for few runs, but only for this piece and up to a fixed degree. A smaller example may exist.

## 4. The proof

The trees are too large to write down, and the proof doesn't.

* **`of_table`**: a table of the numbers of choices at each place has a tree, if no place has more choices than ways to it (`Fits`). Its weights are a polynomial that is computed from the table. The two tables of the test have 283 numbers that aren't zero, and the third one is computed from them.
* **`graft`**: any tree can take the place of an end. This puts the run that waits into the part, and the part into `x₂`.
* **`world`**: an environment from three trees, a genuine `World` of step REP80. It shows one value for each field.
* **`inner_of_tables`**: then all premises of `held_unbalanced` but `Edged` hold as that theorem states them: `Late`, `Fair` for all positive weights, `onward`, `Waits`, `Single` and `Held`.

The kernel only checks tables of numbers. The test file takes about ten seconds.

## 5. Controls

| Control | Lean |
| --- | --- |
| Both edges: in every such environment each part that fits has two runs or more, and neither its first nor its last run waits | `edges`, by step REP189 |
| The same tables with the run at the root, at an edge, or at one of three other places | `moved`: the equation fails |
| The same piece with all ends stopping | `other_piece`: the count fails |
| Step REP177's tree with ten runs is balanced and isn't held, so it is no such example | `ten_never` |
| A table with one choice too many | `too_many` |
| Just one run waits. Nothing is said about several | `just_one` |

## 6. What is not met

**First unmet obligation**: an environment that comes from a client program. This one is a `World` built for the purpose. No term with two shared fields is given whose choices make these trees, and I don't know if there is one.

Also open:

* two pieces that agree on nine tests in such an environment and differ, or a proof that there are none. It would need more than weights;
* several runs that wait. The equation then has a sum over them, and neither the exclusion nor the example covers it;
* weights that depend on the place of a choice. Here no choice has a place, so they add nothing. In an environment with places they could.

I propose no change to the library, and there is no decision for Tim. For the bound of nine tests I would look next at the exact shapes of the trees, not at more weights.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail` (4232 jobs), `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```sh
lake build Cleap.Tests.REP199Inner      # ten seconds after its imports
python3 scripts/rep199/find.py          # 43 seconds, needs numpy and scipy
```

The modules are registered as examples, by their own entry files. No library module, command, setting or CI file changed.
