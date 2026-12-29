# Report: step REP155 (two different trees with equally many ends)

29 December 2026 · Claude for Timothy Barbour · Brief REP155 of the work packages after #1314 (`TASK-LEAN-AFTER-1314.md`, #1379) · Base: step REP154 (#1396), on `5a3df3da925f27308e7ec899c02aec2e32423e3e` (`main` with #1375) · Lean 4.36.0 · Module `Cleap/Bridge/REP155Places.lean` · Tests `Cleap/Tests/REP155Six.lean` · Programs `scripts/rep155/` · Trace [REP155](../trace/REP155.md)

## 1. Answer

**Two different trees that weights can't tell apart are excluded.** The proof compares the trees place by place, and plain counting is enough for it. No two of them are left in the 158 residual cases, `trees` among them. This settles 65 environments for pieces of any length.

| Environments with six runs, all with one value | Step REP143 | Step REP154 | Now |
| --- | --- | --- | --- |
| proved for pieces of any length | 6,771 | 6,856 | **6,921** |
| open | 243 | 158 | **93** |
| all | 7,014 | 7,014 | 7,014 |

**Axioms:** `propext` and `Quot.sound` at most.

`last` stays open, because there the *same* tree goes on for both pieces. For the 93 no pair is known that needs the tenth test, and no proof that there is none. Outside the proved kinds the ten tests of step REP70 stay.

## 2. The argument

Two pieces `R` and `R'` pass the nine tests. `R` ends at the start where `R'` goes on with the tree `D`, and `R'` ends at the start where `R` goes on with the tree `D'`. Both trees have `d` ends. All runs of `x₂` show one value.

1. **The tests give two descriptions of each run.** The run of `R` looks like `D` with a run of `R'` behind each of its ends, and the run of `R'` looks like `D'` with a run of `R` behind each end (`Cut.below`).
2. **Both trees show the start together.** So go through `D` and `D'` at the same time. They have the same choices until one of them ends in a place where the other one goes on.
3. **Below such a place both pieces are known.** Say `D` ends there with the state `y`, and `D'` goes on with `δ` ends. Once both fields are known, the two pieces have equally many runs. So the runs below this place can be counted, and what is unknown in the two counts is the same number (`beyond_leaf`). If `S` is how many own runs each piece has without `x₁`, the two counts differ by `S * (δ - 1)`.
4. **Only ends at the start can make them differ.** Elsewhere the trees of the two pieces agree. Each end at the start makes a difference of `d - 1` (`Places.count`). So below this place `R` ends at the start at least `S * (δ - 1) / (d - 1)` times.
5. **The whole counts allow only so many.** The equations of step REP132 say how often `R` ends at the start in all: `S * (K - d) / (K - 1)` times, where `K` is the number of runs of `x₂`.

So the two trees are excluded if `(d - 1) * (K - d) < b * (K - 1)`. Here `b` is the sum of `δ - 1` over all such places (`beyond`). In `trees` this reads `4 * 1 < 1 * 5`.

If `d = K - 1`, then one place is enough: any two trees that differ are excluded, as long as one of them goes on where the other one ends, and the side condition of `Uneven` holds. That one makes sure that both pieces have equally many own runs without `x₁` (`runs_same`).

The theorem `excluded_differ` holds for any whole weights. The condition `Placed₂` uses the weight 1 everywhere, so it needs no certificate for this part.

## 3. Coverage

`scripts/rep155/places.py` shares no code with Lean. The other cases of an environment still need the fractions of step REP154.

* 65 of the 158 are settled. 12 of them need one pair of weights for the other cases, 43 need two and 10 need three.
* `scripts/rep155/Kernel.lean` gives the kernel a proof of `Placed` for each of the 65 lines. All were accepted, with `propext` and `Quot.sound` only, in about a minute. The list isn't trusted and isn't stored. In a trial two lines for open environments were refused.

## 4. Examples and controls

* `trees_same`, `trees_thrice`: a piece with tosses before, between and after its reads, and an importing client that runs it three times.
* `one_other`: the two trees of step REP143's `no_weights`. Each goes on with one end more where the other one ends.
* `trees_apart`: a pair that `y12` and `yy` tell apart in `trees`. So the nine tests do see a difference there.
* `trees_need`: without the comparison of places the same weights are refused. `trees_weights`: the comparison without weights is refused too.
* `beyond_self`, `uneven_zero`: a tree doesn't differ from itself, and then the condition never holds. So the result says nothing about the same tree on both sides.

There was no separating pair to check.

## 5. First unmet obligation

| What is left, for the 93 | Environments |
| --- | --- |
| **only one piece ends at the start** | **78** |
| the same tree goes on for both, and each end leaves as many ways to read `x₁` as the tree has ends (step REP132) | 10 |
| the piece that goes on ends elsewhere | 3 |
| several of these | 2 |

**The next target is the first line.** `R` ends at the start, `R'` never does, and one tree `D` goes on. No fraction refutes the two equations there. There is no second tree to compare `D` with, so this step's argument doesn't apply. An argument would have to use what `R'` reads in the places where `R` doesn't end at the start.

I recommend no change to a procedure, command or default.

## 6. Limits

* Two fields of one bit, and a piece that gives a bit. All runs of `x₂` show one value.
* The two trees weigh the same. Trees with different weights are left to step REP154's `Twin₃`.
* The limits of the 7,014 environments are those of step REP143. The theorem itself has no bound on runs or lengths.
* **Trust.** As in steps REP18 to REP154: the theorems are about C6's source language and its translation, not about CLeaP's generator (REPORT-C6).

## 7. Checks and reproduction

All with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP155Six
python3 scripts/rep155/places.py --open --certificates /tmp/places.txt      eight minutes on four cores
REP155_PLACES=/tmp/places.txt lake env lean scripts/rep155/Kernel.lean      a minute or two
```

**Shared files changed:** none. The modules are registered as examples by files of their own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
