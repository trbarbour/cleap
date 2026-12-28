# Report: step REP134 (a match on an expression with a match in it)

28 December 2026 · Claude for Timothy Barbour · Brief [REP134](../TASK-LEAN-AFTER-1201.md) (PR 1258) · Base `c0e7d49f` (PR 1257), which has [REP124](REPORT-REP124.md) (PR 1230) · Lean 4.36.0 · New module `Cleap/Bridge/REP134Read.lean` · Tests `Cleap/Tests/REP134Queries.lean`, `Cleap/Tests/REP134Client.lean` · Trace [REP134](../trace/REP134.md)

## 1. Answer

**Nested matches need no new reading rule.** `source%` refuses a query such as

```text
match (let y : Bool := free; match y with | true => x | false => true) with …
```

but not because of its scopes. Lean puts an annotation for the editor (`mdata`, `save_info`) around a match on such an expression, and the reader has no case for annotations.

**`nested% q`** takes the annotations off and gives the rest to the same reader. **`nested_agreement% q`** then proves the agreement with REP124's program, unchanged: the generated program follows the text, with the generator's own labels. It succeeds for all seven nested queries of the tests, and for one with a name in place of the nested term.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. Why the reader can be used

* **Scopes:** an annotation binds nothing, so every index keeps its meaning. Lean's kernel compares the bare term with the original.
* **No rule is copied.** The bare term is given to `source%`'s own reader, by a definition that is dropped again. What the reader refuses for another reason stays refused.
* **The reader isn't trusted.** Its text is checked against the generated program. A text with a captured name is refused.
* **Where `source%` works,** `nested%` gives the same term, tested for seven queries.

## 3. The tests

The counts are from runs in the typed worlds at fuel 1. They are exact, and the text's.

| Query | What it tests | Labels of the text in the program | `true`, `false` |
| --- | --- | --- | --- |
| `nested` of REP124 | was refused | 0, 1 | 3, 1 |
| `shadow` | an inner `x` in front of an outer `x` | 0, 1 | 1, 2 |
| `branchDraw` | an unknown in one branch of the inner match, an equality in the other | 0, 3, 2, 1, 4 | 4, 2 |
| `three` | a match in a match in a match | 0, 1, 2 | 1, 6 |
| `outsideIn`, bit `true` | a bit from outside, read in both matches | 0, 1, 2, 3, 4 | 9, 0 |
| `outsideIn`, bit `false` | the same | 0, 1, 2, 3, 4 | 1, 8 |

`branch_count` and `outside_count` prove the numbers of `branchDraw` and `outsideIn` for every positive fuel, the second for both bits in one world.

**Shadowing:** the text of `shadow` is that of `apart`, where the two unknowns have different names (`scopes`). If the inner match read the outer `x`, the answer `true` would never come (`captured_counts`).

**A name for the shared bit** (`named`) gives another text, with the same labels, counts and answers.

## 4. A count isn't a name

Three programs for `apart`, all in the generator's world (`names_and_counts`):

| Labels | `true`, `false` | Agreement with the text |
| --- | --- | --- |
| the generator's | 1, 2 | proved |
| the two exchanged | 1, 2 | **there is no proof** |
| one label for both | 0, 2 | there is no proof |

So right counts don't show that the names are right. With the labels exchanged only the bindings in the answers differ. After a collision the raw client calls the wrong counts exact.

## 5. Still refused

* **Two scrutinees** in the nested match (`twoAtOnce`). The message now gives the reader's own reason.
* **A pair** in the nested match (`pairIn`). It has a source term, but no text of bits.
* **Two bits from outside, a recursion**, and a query that draws nothing: its program takes no supply of names.
* **A result that can be an unknown** (`leftOpen`): the agreement holds, but the client doesn't count it, as before.

## 6. What is not claimed

* **It isn't proved that `nested_agreement%` always succeeds.** What it returns is checked by the kernel.
* **All annotations are dropped**, not only this one. None has a meaning for the kernel.
* **First unmet obligation:** a nested match on a pair. The texts would need pairs.

`source%`, `agreement%` and `late_agreement%` are unchanged. A case for annotations in `source%` itself would probably be one line. I haven't tried that, and it would change a public reader, so it isn't proposed here.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail` (3,364 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 100,949 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP134Client
```

The three modules are registered as examples, by their own entry files. The generated queries have pins of their own under `Audit/pins`. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.
