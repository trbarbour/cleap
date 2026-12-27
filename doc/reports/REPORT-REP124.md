# Report: step REP124 (the agreement in the generator's order, by a program)

27 December 2026 · Claude for Timothy Barbour · Brief [REP124](../TASK-LEAN-AFTER-1147.md) (PRs 1201 and 1203) · Base `087b1f36` (PR 1199), which has [REP115](REPORT-REP115.md) (PR 1172) · Lean 4.36.0 · New module `Cleap/Bridge/REP124Auto.lean` · Tests `Cleap/Tests/REP124Queries.lean`, `Cleap/Tests/REP124Client.lean` · Trace [REP124](../trace/REP124.md)

## 1. Answer

**`late_agreement% q` now finds the proof that REP115 needed by hand.** It proves that the generated program of `q` is the translation of its own text, with the labels that the generator gives. It covers queries that draw in branches, which `agreement%` refuses.

* **It found the proof for all 16 test queries.** They include both queries that REP115 proved by hand, and three with a bit from outside, for which one proof covers both values.
* **The labels are recovered on the way.** The program hands on the next free label: through the operands before the operator, and through the branch for `false` before the one for `true`. In `oneSide` it arrives at 3 for the unknown in the branch, where the text has 2.
* **The typed counts follow** by REP115's theorems, for every positive fuel (`every_count`, `outside_count`).
* **It isn't trusted.** The kernel checks what it returns. If it fails, it names the place where text and program differ, with the label it expected.

**`agreement%` is unchanged**, and so are the rules of REP76 and REP115.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. How it works

The construct of the text picks the rule, so nothing is searched. There is one rule for each construct of REP115's `LateSim`. Two small ones are new: `share` proves a shared expression once, and the rest for any value in its place. `value` covers a constant and a bit from outside.

The text comes from `textOf` of REP101. Unlike REP76's `ofTm`, that one accepts a draw in both branches and a draw below an operator.

## 3. The tests

| Query | Labels 0, 1, … of the text go to | `true` and `false` |
| --- | --- | --- |
| `oneSide` | 0, 1, 3, 2 | 4 and 2 |
| `inside` | 0, 2, 1 | 6 and 2 |
| `bothBranches` | 0, 2, 1 | 4 and 4 |
| `every` | 0, 3, 2, 1, 6, 8, 7, 5, 4 | 44 and 24 |

`every` has draws in both branches, below `<|>`, below `=:=` and in a shared match. Runs at fuel 1 give the same counts as the texts (`runs`).

**What is refused:**

| Control | What it says |
| --- | --- |
| **Reversal:** the unknown and the equality exchanged, as the text has them | expects `=:=` with the label 2 |
| **Collision:** the unknown has the label of another unknown | expects an unknown with the label 3 |
| **Collision:** the unknown and the equality have one label | expects an unknown with the label 3 |
| **The text with its branches exchanged** | the two differ at a `let` |
| **A world with a wrong type** for the label 3 | `countLate` misses a bit at 3 |
| A result that isn't a bit, a match on another type, two inputs, a draw from a list | a message of its own for each |
| **A nested term:** a match on a `let` with a match in it | refused by the reader `source%` |

* **For the three wrong programs a theorem says that there is no proof** (`no_proof`). So the refusal is right, and not a weakness of the program.
* **The wrong labels matter** (`wrong_counts`). In the generator's world the raw client says 6 and 4 for the reversal, and 6 and 0 for the first collision. It calls both exact, and 4 and 2 are right.

## 4. What is not claimed

* **No proof that it always succeeds** on the fragment. A failure only means that no proof was found.
* **At most one input**, as with `agreement%`. No calls.
* **First unmet obligation:** a text for a match on a nested `let` with a match in it. `source%` would have to read it first.
* **Trusted:** Lean's kernel, `source%` as the reader of the queries, and the meaning of the text.

`late_agreement%` could replace `agreement%` where only the counts matter, because it covers more queries. I propose no change to the library now.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail` (3,253 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 97,166 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP124Client
```

The three modules are registered as examples, by their own entry files. The generated queries have pins of their own under `Audit/pins`. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.
