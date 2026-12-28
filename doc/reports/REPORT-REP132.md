# Report: step REP132 (five runs with one value)

28 December 2026 · Claude for Timothy Barbour · Brief REP132 of the work packages after #1201 (`TASK-LEAN-AFTER-1201.md`, #1258) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` (`main` with #1257) · Lean 4.36.0 · New modules `Cleap/Bridge/REP132Low.lean`, `REP132Same.lean`, `REP132Settle.lean` · Tests `Cleap/Tests/REP132Runs.lean` · Trace [REP132](../trace/REP132.md)

## 1. Answer

**I found no pair of pieces that agrees on nine tests and differs in the tenth one.** A solver looked at all 64 environments that step [REP122](REPORT-REP122.md) leaves open, for all pieces with up to 6 tosses on a way.

**For 62 of the 64 there is now a proof that nine tests are enough**, for pieces of any length. `five`, which step REP122 names, is one of them. The proof uses a new condition on the environment, `Settles₂`, and the kernel computes it.

**Two environments are left**, and they are mirror images of each other. I know exactly which case is left there (section 5). A failed search for weights is not a counterexample: for this case I prove that no weights can refute it.

**Axioms:** `propext` and `Quot.sound` at most, pinned.

## 2. The search

`scripts/rep132/search.py` asks a solver for the forms of two pieces. It leaves out what the pieces give, so its answers hold for all of them.

| Tosses on a way | Environments with a pair | Longest search | All searches |
| --- | --- | --- | --- |
| up to 1, 2, 3 | 0 of 64 | 0.2 s | 10 s |
| up to 4 | 0 of 64 | 1.1 s | 44 s |
| up to 5 | 0 of 64 | 6.5 s | 227 s |
| up to 6 | 0 of 64 | 38.5 s | 1,336 s |

**Control.** Without the ninth test, which runs the piece twice, the same program finds a pair in each of the 64, with at most 3 tosses on a way. So it can find pairs.

Lean doesn't check the solver. The proof below doesn't use it.

## 3. The condition

All runs of `x₂` show one value. Suppose that two pieces pass the nine tests, and that `R` ends at the start where `R'` goes on with a tree `D` that has fewer ends than `x₂` has runs.

Step REP122 looked for one pair of weights that refutes all of this at once. But only finitely many things can be the case:

1. which tree `D` goes on for `R'`;
2. whether `R'` ends at the start too, and which tree `D'` then goes on for `R`;
3. whether one piece also ends in a place where it knows `x₂`, and the other one goes on there.

**Each case can have weights of its own.** In each case the counts of step REP122 are linear equations between four unknown numbers: for each piece its own runs without `x₁`, and those that end at the start. A sum of the equations without a negative factor refutes the case. A program finds the sum, and the kernel checks it. The four pairs of weights `(1, 1)`, `(1, 3)`, `(2, 3)` and `(3, 1)` are enough.

Two cases need more.

**One side weighs almost nothing.** For some trees no whole weights do. An example is `thin`, where I tried all up to 12. One side of each choice has to weigh much less than the other one. Fractions would say so, but Lean's lemmas about them use the axiom of choice. So the weight is an unknown, each count is a polynomial in it, and the lowest coefficients decide (`below_zero`). I also tried 36 pairs of weights from 1 to 30: with those, 31 of the 62 still need this.

**The same tree goes on for both pieces.** Then the equations always have a solution (`twin_same`), so no weights refute it. `same_ends` compares places instead. After a run of `x₂` that leaves `x₁` open, the two pieces have the same form or they don't, and it is the same after each such run. From this it follows that each end of `D` that leaves `x₁` open leaves exactly as many ways to read it as `D` has ends. In most environments no such tree exists.

## 4. Coverage

| Environments of `cover.py --five` with one value | Number |
| --- | --- |
| settled without weights, by steps REP113 and REP122 | 836 |
| settled by step REP122's weights and by this step | 408 |
| settled by step REP122's weights only | 22 |
| **settled by this step only** | **62** |
| **open** | **2** |

* `scripts/rep132/settle.py` counts this. It shares no code with Lean.
* Lean has its own list of the 64 (`open64`). The interpreter finds the same 62 in the build.
* The kernel proves it in `scripts/rep132/Kernel.lean` (`settled`). That takes a minute and a half, so it is not a part of the build.

`Settles₂` does not replace step REP122's condition: 22 environments need the older one. `Most` has both.

## 5. What is left

**The open lemma** (`Rest`) is that of step REP122 for environments of none of the kinds in `Most`. `rest_iff` proves that it is all that is left.

**The first unmet obligation is `pair`.** `x₂` has two runs behind its first side and three behind its second one. After them there are 1, 2, 3, 1 and 2 ways to read `x₁`. All cases but one are refuted. In the last one:

* both pieces end at the start, in different places;
* the same tree with three ends goes on there for the other piece;
* each of its ends leaves three ways to read `x₁`.

That is exactly what `same_ends` allows. The solver finds no such pair up to 6 tosses on a way, so I expect that the case is impossible. A proof would have to follow where these places lie, and not only count them.

## 6. Examples and controls

All choices are at place 1, in the environments and in the pieces.

* `five_same`, `five_thrice`: two pieces with tosses before, between and after their reads, and an importing client that runs them three times.
* `thin_same`: the same in an environment that needs the small weights.
* `five_apart`, `five_client`: a pair that `y12` and `yy` tell apart, and a client that shows the difference.
* `few_weights`: equal weights alone don't settle `five`. `no_zero`: a weight of zero is refused.
* `swapped_scope`: an environment where `x₂` shows both values is out of scope, whatever the weights are.
* `pair_open`: none of the conditions, with these weights, settles `pair`.

## 7. Recommendation

* For two fields the nine tests may take the place of step REP70's ten in all environments of the kinds in `Most`. In the open case keep the ten.
* I wouldn't spend a step of its own on the last two environments. More runs of `x₂`, or a third field, would say more.
* No change to a procedure, command or default is proposed.

## 8. Limits

* Two fields of one bit, and a piece that gives a bit.
* The theorem has no bound on the number of runs, but I checked its condition only for these environments with five runs.
* The list has at most two further choices of `x₁` after each run, and four in all. `x₁` always shows the same value.
* **Trust.** As in steps REP18 to REP122: the theorems are about C6's source language and its translation, not about CLeaP's generator (REPORT-C6).

## 9. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP132Runs
lake env lean scripts/rep132/Kernel.lean             a minute and a half
python3 scripts/rep132/settle.py                     three seconds
python3 scripts/rep132/search.py 5                   a minute and a half on four cores, needs python-sat
python3 scripts/rep132/search.py 3 --without-yy      the control
```

**Shared files changed:** none. The four modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
