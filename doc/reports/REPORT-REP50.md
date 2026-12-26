# Report: step REP50 (bounds on a count when the node budget runs out)

26 December 2026 · Claude for Timothy Barbour · Brief [REP50](../TASK-LEAN-AFTER-726.md) · Base `cf83846a` · Lean 4.36.0 · New module `Cleap/Bridge/REP50Bounds.lean` · Tests `Cleap/Tests/REP50Cuts.lean` · Trace [REP50](../trace/REP50.md)

## 1. Answer

**Yes. A search that is stopped early still gives a lower and an upper bound on the number of ways to each value.** Take a program of [REP31](REPORT-REP31.md)'s language with fresh labels and a result that is read, positive fuel, and any node budget.

* **Lower bound:** the shares of the answers `v` that were found. The share of a path is the number of ways that it stands for.
* **Upper bound:** the lower bound plus the shares of the paths that still wait. All of those ways might give `v`.

What is proved, for every such program:

* **The source's count lies between the bounds** (`Src.ways_between`). For a program without labels the check that the result is read is the only premise left (`Raw.ways_between`).
* **A larger budget gives bounds inside the old ones** (`Src.between_nested`).
* **The bounds meet exactly if the budget wasn't exceeded** (`Src.between_closed`). From [REP36](REPORT-REP36.md)'s bound on they are the count (`Src.between_exact`).

**The runtime's reply isn't enough for these bounds.** It forgets how much is waiting (section 3).

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. Examples

`fixedS` is REP31's example: two unknown bits made equal, one of them fixed to `true`, a draw of three and an unread bit. It has 24 ways to draw. 4 give `true`, 2 give `false`, and the guards refuse 18.

| Nodes | Bounds for `true` | Bounds for `false` | Bounds for `true` from the reply |
| ---: | --- | --- | --- |
| 0 | 0 to 24 | 0 to 24 | 0 to 24 |
| 1 | 0 to 12 | 0 to 12 | 0 to 24 |
| 2 | 0 to 6 | 0 to 6 | 0 to 24 |
| 3 | 0 to 6 | 0 to 6 | 0 to 24 |
| 4 | 0 to 4 | 2 to 6 | 0 to 22 |
| 5 | 2 to 4 | 2 to 4 | 2 to 22 |
| 6 | **4** | **2** | **4** |

The run ends after 6 nodes, where REP36's sufficient budget is 46.

* **Zero budget** gives 0 and the number of all ways.
* **A cut between two children** (`children`): after the root and the child `false` of a one-bit program, `false` has 1 to 2 ways and `true` has 0 to 1.
* **An alias** (`alias`) halves the upper bound as soon as it is posted, before there is any answer.
* **A refused guard** (`refused`): the upper bounds are 4, 2, 1, 0. The program has no way to either value.

## 3. What the reply forgets

The reply has the answers, the flags and the number of nodes. It doesn't have the waiting paths, the failed paths, or the ways that a guard refused.

**No rule that reads only the reply can give this upper bound** (`forgotten`). `sameS` posts `x =:= y`. `full` looks at `x` and gives `true` either way. After one node both have the same reply and the same draws. `full` has 4 ways to `true` and `sameS` has 2. So a rule that is right for every program must allow 4, where the account says 2.

**No new traversal was needed.** REP24's `round` is the runtime's search with a full account, and `searchAt_round` proves that its answers and flags are those of the reply. That projection doesn't include the node count, and nothing here uses it.

**From the reply alone there is a weaker upper bound**: all ways, minus those of the answers with the other value (`replied`). It is right and never better than the one above (`Src.between_replied`). It counts failed and refused ways as still open.

If the flag for the budget is clear, both kinds of bounds are the count.

## 4. When more budget helps

One more node is one more step (`round_succ`). What the step does to the bounds depends on the node:

| Node | Lower bound for `v` | Upper bound for `v` |
| --- | --- | --- |
| Answer `v` | rises by its share | stays |
| Another answer, a failure | stays | falls by its share |
| A posted guard | stays | falls by the ways that it refuses |
| **A plain choice** | **stays** | **stays** (`split_same`) |

**So tightening isn't strict, and choices are the obstruction.** The runtime searches breadth first and meets many choices before the first answer. For three unknown bits that are all read, the first 7 of 15 nodes move nothing, and each of the other 8 settles one way (`late`). A search that goes deep first would settle ways earlier. I haven't tried that.

**The bounds can't be better without looking further** (`both_ends`). Two programs have the same account after one node, and their counts are the two ends, 0 and 2.

## 5. What isn't proved

* **One round, one fuel.** Earlier rounds find the same ways again, so bounds must not be added (`not_added`). A path that fuel cut doesn't count as waiting. Without fuel the bounds can meet at a wrong number (`no_fuel`).
* **The result must be read, and labels must be fresh.** Without either, the bounds can meet at a wrong number (`unread`, `one_label`).
* **Bits only**, in REP31's language. The general lemmas (`valued_between`, `nested`) hold for any program whose tree draws on a finite world, with a reader for its answers.
* **Not a probability.** The bounds say how many ways are open, and nothing about how likely each value is among them.
* **Nothing about the generator.**
* **Trusted:** Lean's kernel, and `Src.outcomes` as the meaning of the source.

**Surprises:** none in the proofs. The useful finding is that posted guards tighten the upper bound at once, and the reply loses exactly that.

## 6. Recommendation

I propose no change to the library. If a client should ever report such bounds, the reply needs one more number per round: the total share of the waiting paths. That needs the list of draws, which only the source has here. So it belongs in a study of its own.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,361 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations audited), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP50Cuts
```

Both modules are registered as examples, by their own entry files. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed. The tests have no generated queries, so there are no new pin files.
