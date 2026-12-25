# Report: step REP27 (a shared result in an environment that is a pair of bits)

25 December 2026 · Claude for Timothy Barbour · Brief [REP27](../TASK-LEAN-AFTER-562.md) · Base `d99d0331` · Lean 4.36.0 · New modules `Cleap/Bridge/REP27Follow.lean`, `REP27Pair.lean` · Tests `Cleap/Tests/REP27Env.lean` · Trace [REP27](../trace/REP27.md)

## 1. Answer

A closed program `d` is fixed and gives a pair of bits `(x₁, x₂)`. A piece with this pair free gives a bit `y`. The client shares both: `let p := d; let y := e; t`. Which observations decide whether two pieces `e` and `e'` agree under every such client?

REP5 and REP18 already give a sufficient family: ask for the three bits in every order, without repetitions. That is 15 tests. **Eight are enough, and none of the eight can be left out.**

| When `y` comes | Tests |
| --- | --- |
| first | `y`; `(y, x₁)`; `(y, x₂)` |
| after one field | `(x₁, y)`; `(x₂, y)`; `(x₁, y, x₂)`; `(x₂, y, x₁)` |
| after both fields | `(x₁, x₂, y)` |

```text
pair_env_iff : e and e' agree in the eight tests, in the environment d
  ↔ ∀ t, Agree (let p := d; let y := e; t) (let p := d; let y := e'; t)
```

`t` is any client of C6's language with any result type, and it may use `p` and `y` any number of times. What agrees is REP5's outcome: the value, the events in order with place and alternative, the alternatives left, or the place at which the run waits.

So the rule is: some fields, then the result, then **at most one** field more. The order of the fields before the result doesn't matter.

**Testing each position separately is not enough**, and neither are all tests of one or two bits.

**Not assumed:** step REP21 (PR 578), repeated calls of the piece, or constructor-only observers. Pairs with unknowns are REP23's subject.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. Why seven tests can go

* **Four contain no result:** `x₁`, `x₂` and both together in either order. The environment is the same in both programs (`env_same`).
* **`(y, x₁, x₂)` and `(y, x₂, x₁)`** follow from `y`, `(y, x₁)` and `(y, x₂)` (`res_two`). After the piece either a field is known, or no choice of the environment has been made at all (`piece_touches`): an environment is entered only by asking for one of its two fields. If a field is known in one program, asking for it costs nothing there. The tests with one field say that it costs nothing in the other program either (`known_across`). Then only one field is left to ask for. If nothing was decided in either program, both go on with the same untouched environment (`cross`).
* **`(x₂, x₁, y)`** follows from `(x₁, x₂, y)` (`two_res`). If two bits are asked for in one order and a result comes, there are alternatives that give the same bits and the same decisions in the other order (`demands_swap`). The piece sees only what has been decided, not in which order.

The last point is not special to an environment. `demands_swap` holds for any lifted value of C6's translation whose decisions have two alternatives.

## 3. Each of the eight is needed

For each test there are two pieces and an environment that this test tells apart and the other seven don't (`none_redundant`). All coins have one place, so an event says that a coin was tossed and what it gave, and not which coin it was. `c` and `g` are coins of the environment, `o` is a coin of the piece, and `a; b` asks for `a` and ignores it.

| Test | Environment `(x₁, x₂)` | Pieces |
| --- | --- | --- |
| `y` | `(c, c)` | `x₁; false` and `false` |
| `(y, x₂)` | `((c; true), c)` | `x₁; o; false` and `o; x₁; false` |
| `(x₁, y, x₂)` | `((c; true), g)` | `x₁; x₂; o; false` and `o; x₂; x₁; false` |
| `(x₁, y)` | `((c; true), (g; c; true))` | `needs_fst` in the tests |
| `(x₁, x₂, y)` | `((c; true), (g; true))` | `needs_both` in the tests: once both fields are known, the result is the next coin or the one after |

The other three tests are mirror images.

**The example with an unused field** is the second row (`not_separately`). Neither piece mentions `x₂`. Both ask for `x₁`, whose coin is also the coin of `x₂`, and for a coin of their own, in a different order. Every test but one agrees. Only `x₂`, asked for after the result, shows which of the two coins was the environment's. Pieces that ask only one question can't do this (section 4), so the example is as small as it can be.

**Three fields need more** (`three_fields`). In the environment `(c; true, if c then f else g, c; f)` the pieces `x₁; o; false` and `o; x₁; false` agree in all orders with at most one field after the result, and `(y, x₂, x₃)` tells them apart. Once `c` is known each of the last two fields is one coin, and only the two together show whether it's the same coin. This is where the argument of section 2 stops: with two fields, a known field leaves only one to ask for.

## 4. A finite test, independent of the proof

`scripts/rep27/orders.py` models the clients directly: pieces are decision trees over `x₁`, `x₂` and coins, and environments are pairs of decision trees over two shared coins.

| Command | Result |
| --- | --- |
| `python3 scripts/rep27/orders.py 500` (2 minutes) | all 590 pieces of depth 2 in 500 of 5,476 environments, seed 1: 175,376 comparisons of pieces that agree in the eight orders, 0 differ in another order |
| the same run | pieces with one question that only the unused field tells apart, in all 5,476 environments: 0 |

A small sample misleads here, as in REP18: at this size only `y`, `(y, x₁)` and `(y, x₂)` are seen to be needed. The pieces for `(x₁, y)` and `(x₁, x₂, y)` are larger, and the last was made by hand.

Before the proof I used a faster throwaway program on pieces of depth 3. It made about 176 million such comparisons in 180 environments without a counterexample. It isn't kept, so take the table and not this figure as evidence. The theorem doesn't depend on either.

## 5. What is left

* **Larger environments.** What suffices for three fields or more is open. `three_fields` refutes only the rule "at most one field after the result". I expect one field fewer than the environment has to suffice after the result. This is a conjecture, not proved and not searched. That the order of the fields before the result doesn't matter should carry over, since `demands_swap` is general, but only the case of two bits is proved.
* **Results of other types than a bit**, and clients that run the piece at each use. The second is REP21's question, answered there for an environment of one bit.
* **One environment for both pieces.** `d` is the same on both sides.
* **Trust.** As in REP18: the theorems are about C6's source language and its translation. That CLeaP's generator is this translation is not proved (REPORT-C6). Recursion, unknowns, failure and a demand for a constructor alone are outside of the language.

## 6. Checks and reproduction

Written on the base above and then moved to `main` at `2ea118ab`. There, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP27Env
python3 scripts/rep27/orders.py 500
```

**A practical note.** Running the clients in the kernel took 2.5 minutes for the examples. By `test_iff_demands` the readings of the lifted value decide the same, as REP16 found, and all examples together now build in 10 seconds.

**Shared files changed, all by additions:** `Audit/Library.lean` (two modules), one import each in `CleapTests.lean` and `Cleap/Bridge/E9Tests.lean`, and the generated lists `Audit/InventoryExamples.lean`, `Cleap/Bridge/AuditAllImports.lean`, `E3CompanyV5.lean` and `E3CompanyV7.lean`. No declaration is generated, so there are no pins. The new modules have a namespace of their own, `Cleap.Trace.Obs.PairEnv`, because REP21 has a `Known` too. No production, CI, command or policy change.
