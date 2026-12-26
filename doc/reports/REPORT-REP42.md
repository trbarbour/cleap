# Report: step REP42 (one environment, two uses of a piece)

26 December 2026 · Claude for Timothy Barbour · Brief [REP42](../TASK-LEAN-AFTER-692.md) · Base `7377f536` (`main` with #698) · Lean 4.36.0 · New modules `Cleap/Bridge/REP42State.lean`, `REP42Uses.lean` · Tests `Cleap/Tests/REP42Twice.lean` · Search `scripts/rep42/uses.py` · Trace [REP42](../trace/REP42.md)

## 1. Answer

A closed program `d` gives a shared environment `x` its value, and a piece `e` may read `x`. There are two ways to use the piece twice.

```text
shared:  let x := d; let y := e;      (y, y)        the second demand finds y
rerun:   let x := d; let code y := e; (y(), y())    the piece runs twice, with the one x
```

1. **Between the two single tests there is no implication, in either direction.** Each direction has a pair of pieces against it (section 2).
2. **All clients that share the result, together, imply agreement for every client that runs the piece again, and conversely** (`uses_iff`). This holds for an environment and a result of **any type**. REP21 proved it for an `x` that is one bit and left the rest as a conjecture. The conjecture is now a theorem.
3. **For one bit, the strongest implication from shared tests to `rerun`** (`three_give_rerun`): a set of the tests `y`, `(x, y)`, `(y, x)` implies agreement under `rerun`, for all environments and pieces, exactly if it has all three.
4. **Conversely `rerun` alone implies none of the three**, and `rerun` with `y` and `(x, y)` still doesn't imply `(y, x)` (`rerun_gives_none`).

So the finite lists of tests made for shared results are safe for pieces that run at each use: REP29's orders for any nesting of bits (`fields_code`), and REP32's 23 orders for three fields (`three_fields`). There is no need for tests with several runs.

**Axioms.** `propext` and `Quot.sound` at most, pinned for six headline theorems. No earlier procedure was changed.

## 2. The pieces that the brief asks for

All are checked by the kernel. Coins have the same place, so only the number, order and alternatives of the events count.

| Piece | Demanded twice | Run twice | |
| --- | --- | --- | --- |
| a choice of its own (`toss`) | one toss | two tosses | the two ways differ |
| reads the field (`x`, a coin) | one toss | one toss | the same |
| ignores the field (`false`) | none | none | the same |

**A difference between the two ways says nothing about two pieces.** `toss` and a version of it with a detour differ between the two ways, each of them, and agree with each other under every client of both kinds (`no_refutation`).

**`shared` doesn't imply `rerun`** (`shared_not_rerun`). Let `x` be a coin. The pieces are `x`, and a coin of its own. Each shows one toss when the result is shared. Run twice, `x` tosses once and the other twice.

**`rerun` doesn't imply `shared`** (`rerun_not_shared`). Let `x` toss two coins and be `false`. One piece tosses a coin of its own and drops it; the other asks for `x`. Run twice, the first tosses once in each run, and the second twice in the first run and not at all in the second. That is the same log. Run once, it is one toss against two.

**A second demand of a shared result is no observation at all** (`again_iff_once`): `(y, y)` and `y` tell the same pieces apart, in an environment of any type.

## 3. Why all shared tests are enough

The difficulty is the second run. The first run has used the environment, and the two pieces may have left it in different states.

1. **What a run does to the environment, a client could have done** by asking for some fields in some order (`run_reach`). So the state after the first piece's run is one that a test with these fields before the result has met. From that state the two pieces run alike.
2. **The two states are alike for every later demand of the environment.** That is what the tests with fields after the result say.
3. **A piece can't tell two such states apart** (`both_env`), since all that it does with the environment is to demand fields.

The second run of the first piece goes, by (1), like a run of the second piece from the same state, and that goes, by (2) and (3), like its run from its own state.

`Alike` (`REP42State.lean`) makes this precise. Two programs in two states are alike if every sequence of demands adds the same events. It speaks only of what is **added**, because the logs before may differ, and so it can be composed. REP21's proof needed a private copy of `x` for each run, which had to catch up; with a composable relation that isn't necessary. `Kept` says that the environment and each run, past or future, stay alike whatever the client does.

`crossed_anyway` is an example with two fields: after one run the first toss belongs to the first field in one program and to the second field in the other, and no client sees it. `crossed_shown` is its control: with fields that show their coins, one read after the result tells these pieces apart.

## 4. What was searched, and what stays open

`scripts/rep42/uses.py` reads programs as trees of coins and shares no code with Lean. Its assertions repeat section 1. For one field it compares 2,954 pieces in 10 environments, and for two fields 1,230 pieces in 7 environments, under every client with up to four runs or reads: 5,066 and 4,210 couples that agree in all shared orders agree in all of them.

It also looked for implications that are **not proved**, for one bit `x`. The search found no couple against these:

* `rerun` with `y` implies `(x, y)`, and `rerun` with `(y, x)` implies `y` and `(x, y)`. Then `rerun` and `(y, x)`, two tests, would decide every client of one bit.
* **Three runs** `(y(), y(), y())` alone imply `y`, `(x, y)` and `rerun`.

These would lower the number of tests, not change what is decided. A proof seems to need an average over the lists of alternatives, as in REP32, and I haven't got one. Failure to find a counterexample among small pieces is no proof.

**Not covered.** Different environments on the two sides, although REP18's `fixed_iff` allows them for shared results; recursion, unknowns and failure, which the language doesn't have. As in REP18 the theorems are about C6's language and its translation, not about the generator.

## 5. Checks

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py`, `value_readers.py`, and `scripts/rep42/uses.py`. The self-tests of the checks are left to CI.

```text
lake build Cleap.Tests.REP42Twice
python3 scripts/rep42/uses.py
```

**Shared files changed: none.** The three modules are registered as examples by `Audit/examples/*.entry`.
