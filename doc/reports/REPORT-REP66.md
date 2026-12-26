# Report: step REP66 (a client that chooses its next test from what it has seen)

26 December 2026 · Claude for Timothy Barbour · Brief REP66 in `doc/TASK-LEAN-AFTER-811.md` (PR 867) · Base `01be3ec8` (#863), which contains REP43, REP47 and REP58 · Lean 4.36.0 · New modules `Cleap/Bridge/REP66Tester.lean`, `REP66Shared.lean` · Tests `Cleap/Tests/REP66Adaptive.lean` · Trace [REP66](../trace/REP66.md)

## 1. Answer

The answer depends on what the client is told after each test.

| The client learns | Least worst-case cost for four fields | In Lean |
| --- | --- | --- |
| only whether the two pieces agree | **exactly 57**, as for a fixed family | `adaptive_minimum` |
| what the two pieces do, as trees | **at least 16 and at most 57** | `trees_bounds` |

**The two models really differ.** For the twelve witnesses of [REP47](REPORT-REP47.md) as inputs, the first client needs at least 10 tests (`known_least`), and the second does with 2 (`known_two`).

**So the target of 57 fails to follow for trees.** REP47's witnesses don't share a transcript as they stand: their left pieces all look different in one single test (`look_apart`). Section 5 has what is missing, and why I expect fewer than 57.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The cost model

The setting is that of [REP58](REPORT-REP58.md). A closed program gives four bits, the *fields*, in any nesting. An *order* `(g, t)` is a test that asks for the fields `g`, then for the result, then for the fields `t`. There are 168 of them.

A `Tester` is a decision tree: a verdict, or an order and what to do for each report. The next order may depend on all reports so far. **The cost for given reports is the number of orders on the path**, a repeated one included. The worst case is over all reports.

A tester is right if its verdict is "yes" exactly when no client tells the two pieces apart, for every environment and all pieces.

One lemma carries the lower bounds (`meets_block`). Suppose that other reports, the same outside of a block of orders, need another verdict. Then the path has an order of the block. A bound needs disjoint blocks and **one common list of reports**.

## 3. Reports of agreement only

Two equal pieces give the report "agree" in every order. That is one list of reports for all environments. REP47 has for each of the 140 groups a witness that differs only in this group. So the path without any difference has an order of each group (`path_hits`), and REP58 gives 57 (`adaptive_least`).

**The environments of the witnesses may differ here**, because the client never sees them. The bound is exact: ask the 57 orders of REP58 one by one and stop at the first difference.

## 4. Reports of trees

A `View` is anything that a client may see of a piece in an order. The lower bound uses only that pieces which agree in an order look the same there (`Respects`), so it covers the whole tree of runs. `JudgesTrees` is the concrete case, with the trees of [REP38](REPORT-REP38.md) as reports. It assumes nothing of a view.

**One environment and one left piece serve for 16 differences** (`shared`). Each field waits for its own coin. For each set `g` of fields there is a right piece that differs only in orders with exactly `g` before the result.

* REP38's `hide_iff` makes a difference that only those see who ask for a field *before* the result. `veil_iff` is the opposite: only those see it who *don't*.
* The left piece tosses coins to choose one of 16 pieces, and the right piece changes one of them. A client sees a difference exactly if it sees one of some component (`mix_iff`).

So each tester asks at least one order for each set `g` when the two pieces are equal (`seeing_least`). The environment and the left piece depend neither on the tester nor on the view.

## 5. What is missing for 57

**The missing lemma** is the premise of `sharing_bound` with 57 blocks: one environment, one left piece, and for each of 57 disjoint blocks a right piece that differs only there. With `n` blocks the bound is `n`.

**A checked obstruction** (`LastField.Piece.last_field`). Let one field be left that has one value only. If two pieces agree before the field is known, and agree once it is known, then they agree also when it is asked for after the result. So a witness for that last test needs a field with two values. This is proved in a small model of its own, which isn't linked to the source language.

**An argument, not a proof, that the 140 groups can't share.** Take the two groups "all but `a` before the result, then `a`" and "all but `b` before the result, then `b`".

1. The witness for the second needs that `b` has two values, by the obstruction above.
2. The witness for the first differs only if `b` is known before the result. So the two pieces ask for `b` at different points of some run. If `b` shows two values, I expect a client that asks for `b` after the result to see this. Then `b` must have one value.

Step 2 is the open part: I have it on paper only where the coins of the fields are independent. Even so, it would only exclude this kind of proof. **Whether some tester with trees needs fewer than 57 orders in the worst case is open.** I found none.

## 6. The case that separates the two

The inputs are the twelve witnesses of REP47 over four labels, each with its own right piece or with two equal pieces. Both testers know that there are no other inputs.

* **Agreement only:** ten of the witnesses differ in disjoint sets of orders, so 10 tests are needed.
* **Trees:** the order "result, then field 1" shows which witness it is, because the twelve left trees are different. The second test is one in which this witness differs.

This is a case about a restricted class of inputs. It shows that no simulation turns a tester with trees into one with reports of agreement at the same cost for each class. It doesn't lower the 57 for all inputs.

## 7. Controls

| Control | What it shows |
| --- | --- |
| `twice` after its first order only | one of the witnesses still looks like two equal pieces |
| all four fields before the result | the pieces for this set differ, and with one field less they don't |
| the fields `0`, `1`, `2` before the result | the pieces differ without a later field, and not if `3` follows, as `last_field` says |
| a tester that asks nothing | isn't right |

## 8. Limits

* **Four fields that are bits**, and a result that is a bit. The model of a tester has no such limit.
* **Orders of the 168 only.** Other orders of the fields before the result say the same (REP58, `same_canon`). A tester that asks one field after another and stops inside an order isn't covered.
* `seeing_enough` assumes that equality of views can be decided. `trees_bounds` has no such assumption, but speaks of the environments and pieces of REP38's coin model.
* **Trust.** As in REP29, REP38, REP47 and REP58: the theorems are about C6's source language and its translation. That CLeaP's generator is this translation is not proved (REPORT-C6).

## 9. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,569 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations audited), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP66Adaptive
```

**Shared files changed:** none. The three modules are registered as examples, by a file each in `Audit/examples/`. No production, CI, command or policy change.
