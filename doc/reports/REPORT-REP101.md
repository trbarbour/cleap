# Report: step REP101 (the generator's labels and the typed world for one query)

27 December 2026 · Claude for Timothy Barbour · Brief [REP101](../TASK-LEAN-AFTER-976.md) (PR 1017) · Base `b65696a3` (PR 1048), which has [REP85](REPORT-REP85.md) and [REP91](REPORT-REP91.md) · Lean 4.36.0 · New module `Cleap/Bridge/REP101Routes.lean` · Tests `Cleap/Tests/REP101Queries.lean`, `Cleap/Tests/REP101Client.lean` · Trace [REP101](../trace/REP101.md)

## 1. Answer

**The two routes join on REP91's fragment, and there is a generated example whose labels change.** REP85 reads a query with the labels in the generator's order. REP91 counts a query in a typed world, for labels in the order of the text. The query `swapped` has an equality in each branch, and the generator exchanges their labels. REP91's client counts it, and `lateQuery_exact` proves that the exact count is that of the text. `lateQuery_total` says that REP85's count is the same number.

**But only labels of equalities change there. Labels of unknowns never do** (`draws_stay`). For those the query needs an unknown that is declared in a branch or below an operand, and REP91's fragment has none. **The missing constructor is a local `free`.**

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The common fragment

It is what REP91 translates: unknown bits in front, then matches, `x =:= y` between unknowns, `&>`, and the results `true` and `false`. In REP85's language every text of it has a translation too.

* **`late_guards`:** the two orders of labels give the same term but for the names of guards, at every fuel and place. No probe reads the name of a guard, so the generated term, the text's term and the typed text can't be told apart (`late_alike`).
* **`late_flat`:** the world with the generator's labels is that of the typed text, name for name.
* **The reader.** REP76's `ofTm` refuses a text if both branches have something to number, so it refuses `swapped`. `textOf` is the same reader without that check, which the generator's order makes needless.
* **The result must be read.** `lateQuery_exact` has REP76's check `reads` as a premise. In this fragment it always holds (`joined_reads`). I kept the premise, so that a larger fragment can't lose it unnoticed.

## 3. Outside: a local `free`

`inside` declares one unknown in each branch. The generator numbers the one for `false` first, so the labels 1 and 2 of two unknowns are exchanged, and by `draws_stay` it has no typed text.

`typed_exact` says what is enough for any generated query: some typed text that a probe can't tell from it. For `inside` I wrote one by hand, with the three unknowns in front **in the generator's order** (`inside_alike`). Then the exact count is right at every positive fuel and budget (`inside_exact`). So REP77's language needs no change for this query. What is missing is a translation that moves local unknowns to the front, in the generator's order, with a proof.

## 4. The controls

| Control | Result |
| --- | --- |
| `swapped`, labels in the order of the text | not the generated program, so REP91's own theorem doesn't apply; no probe can tell, and the count is right (`reversed`) |
| `inside`, unknowns in front in the order of the text | a probe can tell, and the answers have other names. **The counts are the same**, as all unknowns are bits (`inside_reversed`) |
| An unknown left out, the name of an equality as an unknown, another order | refused, with the entry (`wrong_world`) |
| A query that asks for `true` only, with the text that asks for a bit | **the client accepts it** and says 6 and 0, where the text has 6 and 2. No agreement proof exists (`wrong_demand`) |
| A result that nothing reads | refused, `reads` is false. The agreement holds, and REP69's client alone says 4 and 4 and calls them exact, where 6 and 2 are right (`unread_result`) |

## 5. What is not claimed

* **Agreement is proved by hand for each query**, as in REP85. `agreement%` of REP76 still works only for labels in the order of the text.
* **At the root of the supply, at positive fuel**, as in REP91.
* **The counts can't show a wrong order of unknowns** as long as all are bits. The names can.
* **First unmet obligation:** a translation for a local `free`, and a proof that moving it to the front keeps the count. The text counts each draw in both branches, so the numbers should stay. I haven't proved it in general.
* **Trusted:** Lean's kernel, `source%` as the reader of the query, and the meaning of the text.

I propose no change to the library.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,919 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 90,355 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP101Client
```

The three modules are registered as examples, by their own entry files. The generated queries have pins of their own under `Audit/pins`. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.
