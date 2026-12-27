# Report: step REP85 (labels in the generator's order)

26 December 2026 · Claude for Timothy Barbour · Brief [REP85](../TASK-LEAN-AFTER-928.md) (PR 976) · Base `aa683e36` (PR 920), with [REP13](REPORT-REP13.md), [REP35](REPORT-REP35.md) and [REP67](REPORT-REP67.md) · Lean 4.36.0 · New modules `Cleap/Bridge/REP85Order.lean`, `Cleap/Bridge/REP85Count.lean` · Tests `Cleap/Tests/REP85Queries.lean`, `Cleap/Tests/REP85Client.lean` · Trace [REP85](../trace/REP85.md)

## 1. Answer

**Yes, the labels can follow the generator's order without changing a choice.** REP35 labels an operator before its operands, and the branch for `true` before the one for `false`. `@[logic]` does the reverse of both. For every program of REP35's language:

* **There is an explicit bijection of the labels** (`Raw.move`, with its inverse), and moving the old labels gives the generator's (`late_move`).
* **The search is the same with moved names** (`late_search`): the same answers in the same order, the same flags and the same number of nodes. This holds at every fuel, place and budget, also if the search was cut.
* **The world moves in the same way, and each value keeps its share** (`late_world`, `late_shares`).
* **So the count of the source is the count of the generated query** (`Late.count`), with the world in the generator's order.

Four generated queries that lie outside [REP76](https://github.com/trbarbour/cleap/pull/933)'s fragment, because they draw in branches or below operands, are now counted this way.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The bijection

It is built from the text, from two moves with their inverses:

| Construct | Order of the text | Generator's order | Move |
| --- | --- | --- | --- |
| `a <\|> b`, `a =:= b` | operator, `a`, `b` | `a`, `b`, operator | exchange a block of one with the block of both operands |
| `match e with \| true => t \| false => f` | `e`, `t`, `f` | `e`, `f`, `t` | exchange the two branches |
| `let x := e; b`, `a &> b` | first, second | the same | two blocks side by side |

I also considered proving the new translation correct from the start, as REP35 did, or proving only that some renaming exists. The first repeats REP31's proof for each order. The second gives no world that one can write down. The bijection reuses the old theorem unchanged, and it is computed.

## 3. The queries

| Query | Draws at (order of the text → generator) | Bound | Count of `true` | Count of `false` |
| --- | --- | ---: | ---: | ---: |
| `bothDraw`: both branches draw, one draw is unused | 0, 1, 2, 3 → 0, 2, 3, 1 | 31 | 12 | 4 |
| `nestedEq`: an equality below an equality, with a draw inside | 0, 3 → 0, 1 | 7 | 1 | 1 |
| `aliased`: a draw bound to another one in a branch | 0, 1, 3, 4 → 0, 1, 3, 2 | 31 | 6 | 6 |
| `below`: a coin and an unknown below `<\|>` | 0, 1, 2 → 2, 0, 1 | 15 | 4 | 4 |

In `aliased` and `nestedEq` the operators of the equalities take labels too, so a draw can get the label that an operator had. For each query the agreement with its text is proved at every fuel and place, and the counts hold at every place, positive fuel and budget from the bound on. `runs` computes the searches as a check from outside.

## 4. What fails

* **Equality of the traces, if the names are observed** (`traces_differ`). The maps of the answers differ for all four texts, so the two programs aren't equal (`not_old`), and `late_search` needs the bijection. A client that reads only values, flags and nodes can't tell them apart (`late_visible`).
* **The world of the other order** (`old_world`). For `nestedEq` it names an operator instead of a draw, and each value counts 2 instead of 1. **For `bothDraw` the mistake can't be seen:** the names are the same, each draw has two alternatives, and the count is right. With a draw of three alternatives it shows: 8 instead of 7 (`uneven`). So a test on bits alone doesn't check the order of a world.
* **Leaving out one exchange** (`each_exchange`). `bothR` is moved only by the exchange of the branches, and `nestedR` only by that of the operator.

## 5. Where it stops

* **The first unmet obligation is the agreement of the generator for every query.** That `@[logic]` uses this order is proved for the four queries here, each by a short proof by hand. It isn't proved for the generator.
* **REP76's command still refuses these queries.** It compares with the order of the text. `Late` is the statement that it would have to prove instead, and nothing here changes it.
* **Calls and recursion are outside**, as in REP35: a called function draws at places below the caller's label, and this bijection moves only the last component of a place.
* **Bits, and one round.** The renaming of terms (`renL`) is for the reference's bits. REP13 has it for numbers.
* **Trusted:** Lean's kernel, and `Raw.outcomes` as the meaning of the source.

**Surprises:** none. The generator's order was found in REP76, and the case of `=:=`, which REP76 assumed, is now confirmed (`nested_agrees`).

I propose no change to the library.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,739 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 86,306 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP85Client
```

The four modules are registered as examples, by their own entry files. The generated queries have pins of their own under `Audit/pins`. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.
