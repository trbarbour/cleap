# Report: step REP39 (can a last demand make every bit result readable?)

26 December 2026 · Claude for Timothy Barbour · Brief [REP39](../TASK-LEAN-AFTER-692.md) · Base `7377f536` · Lean 4.36.0 · New module `Cleap/Bridge/REP39Demand.lean` · Tests `Cleap/Tests/REP39Bits.lean` · Trace [REP39](../trace/REP39.md)

## 1. Answer

**Yes, with a match and no new draw.** A program of [REP31](REPORT-REP31.md)'s language may return an unknown bit that nobody read. The search then gives one open answer that stands for both `true` and `false`, and REP31's count excludes such programs. The last demand is

`match p with | true => true | false => false`

* **Every result is read**, for every program (`Src.read_settled`).
* **The source has the same results**, each as often as before and in the same order, failures included (`Src.read_outcomes`). The draws and labels are those of `p`, and `p` is written once, so sharing is untouched.
* **REP31's count then holds for every program with fresh labels** (`Src.count_read`), if the node budget sufficed. These two premises remain explicit.

**The cost is two nodes for each open answer, exactly** (`Src.read_trace`). If the result was read already, the whole search is the same, for every budget (`Src.read_same`).

**The longer search isn't needed for a count.** One may split each open answer afterwards into its two halves, with the budget of `p` alone (`Src.ways_halves`).

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems. `Src.read_settled` uses none.

## 2. What changes in the search

At each node the runtime probes the term. **The demand changes one reply** (`probe_read`): "the answer is the unknown `i`" becomes "choose `i`". This holds for every term and every map, linked or not, at every fuel above 0.

After that choice the program gives the chosen bit at once (`probe_choose`). The proof shows that a decision on a choice without an entry moves no representative and breaks no guard that held. It uses that the map is linked and well scoped.

| | Without the demand | With it |
| --- | --- | --- |
| An open answer | one, with share `s` | two, with share `s/2` each |
| Any other answer, failure or cut by fuel | as it is | the same |
| Nodes visited | `N` | `N + 2 · (open answers)` |
| Least budget that suffices | `N` | `N + 2 · (open answers)` |
| Assignments of the world | as they are | the same |

**The order can change.** The two halves lie one level deeper, so an answer that came after the open one may now come first (`order`). The theorem says "up to the order".

The least budget is exact because of a general fact: for any program, a round is cut exactly if its budget is below the number of nodes of the finished search (`searchAt_runs`, `Src.least_budget`).

## 3. The cases

Nodes and answers are from the runtime. Each budget at the edge was also tried with one node less, for the free bit and for `x <|> true`.

| Program | Open answers | Nodes before and after | Answers before and after |
| --- | ---: | --- | --- |
| a returned free bit | 1 | 1, 3 | 1, 2 |
| two aliases, `(x =:= y) &> x` | 1 | 2, 4 | 1, 2 |
| two names for one draw, read by the program | 0 | 3, 3 | 2, 2 |
| a guard that fixes the bit, `(x =:= true) &> x` | 0 | 2, 2 | 1, 1 |
| `x`, beside a draw that nobody reads | 1 | 1, 3 | 1, 2 |
| a constant | 0 | 1, 1 | 1, 1 |
| `x <|> true` | 1 | 3, 5 | 2, 3 |

* **Aliases:** the demand asks the representative once. It doesn't ask once for each name.
* **The unused draw stays unread.** Each of the two answers still stands for both of its values.
* **REP31's check on the source is cautious.** It calls the shared bit and the fixed bit unread, though no answer is open. The demand costs nothing there.

## 4. Wrong ways to read a bit

**Taking an unread value for `false`.** `false` gains exactly what `true` loses: half the share of each open answer (`Src.misread`). For the free bit this reader reports 0 and 2, where each value has one way. The total stays right, so a check of the total doesn't find the mistake.

**Asking `p =:= true`.** The result is read, but the ways to `false` have become failures (`only_true`).

**Guessing with a new draw**, `((x =:= true) &> true) <|> ((x =:= false) &> false)`. Each way to draw becomes two, and one of them fails. So the ways of each value stay the same, while the world is twice as large (`Src.guess_ways`). The free bit needs five nodes instead of three, and a constant needs three instead of one. The new draw also needs a label of its own: with the label of the bit, every guess is wrong and no answer is left (`guess_reused`).

## 5. The design choice

| Way to read | New draw | More nodes | Works afterwards | Comment |
| --- | --- | --- | --- | --- |
| a last match | no | two for each open answer | no | **use it where a client wants bits as answers** |
| split the answers afterwards | no | none | yes | **enough for a count**, but a client must know the rule |
| guess and compare | yes | also for constants | no | changes the world |

## 6. What isn't proved

* **Freshness remains a premise.** With one label for two draws the demand reads a different program (`not_fresh`).
* **The budget remains a premise.** With one node too few a value is missing, and `budgetCut` tells (`too_few`). I give the exact change of the budget, and no bound from the source.
* **Fuel:** the demand needs one unit. Without fuel the open answer is lost (`no_fuel`).
* **Bits only.** An unknown with arguments, such as a number, can't be read by one match with finitely many constants. For a finite type without arguments the same proof plan should work with one node for each value. I haven't tried it.
* **One round, and no claim about the generator.** No command or default changes.
* **Trusted:** Lean's kernel, and `Src.outcomes` as the meaning of the source.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,317 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations audited), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP39Bits
```

**No shared file changed.** Both modules are registered as examples.
