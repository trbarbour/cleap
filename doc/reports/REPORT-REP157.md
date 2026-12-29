# Report: step REP157 (a recursive caller at fixed fuel)

29 December 2026 · Claude for Timothy Barbour · Brief REP157 of the work packages after #1314 (`TASK-LEAN-AFTER-1314.md`, #1379) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` (`main` with #1375), which has [REP146](REPORT-REP146.md) and [REP145](REPORT-REP145.md)'s change of `source%` · Lean 4.36.0 · New module `Cleap/Bridge/REP157Recursion.lean` · Tests `Cleap/Tests/REP157Queries.lean` and `Cleap/Tests/REP157Client.lean` · Trace [REP157](../trace/REP157.md)

## 1. Answer

**A definition that calls itself now has a text, and the generated program follows it by proof**, at fuel 0, at every successor, and for known and unknown numbers. The text has fuel, as the brief asked. It must have: no fuel serves every number (`no_uniform`).

* **Agreement** (`Rec.follows`): the generated term is the text's, with the same labels, for every number tree and all trees as arguments. It is proved for four recursions. The generator's equations hold by `rfl`, and two small proofs by rules remain, one for each branch.
* **Meaning** (`Rec.run_says`): the recursion also has a meaning with no fuel in it. For an unknown number `d` the program gives exactly that from the fuel `d + 2` on. With less it gives that or `cut`.
* **A cutoff isn't a failure** (`Rec.fail_real`): if the program fails at some fuel, the definition has no value there. Only a `cut` is open.

**Limit:** the texts are written by hand, except for the called definition, which comes from `source%`. The public reader refuses a recursion that changes an argument. That is the missing rule, section 5.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The text

`Text` is a body over bits. It has draws, matches, `let`, `&>`, the body of another definition, and the self-call. `Rec` has a body for `zero` and one for a successor. Only the second may call itself, which its type says.

* **Binding order and sharing** are those of step REP146. An argument is bound first, and the self-call gets variables. An answer or a draw that is used twice is one tree.
* **Annotations.** `source%` reads a match inside another match since step REP145. So the text of the called definition `veiled` is what the reader gives (`veiled_read`).
* **Labels.** The body for a successor goes on after the labels of the body for `zero`. Each self-call has a label of its own.

**Where the fuel goes.** A known number costs nothing. An unknown one costs a unit for each constructor that is found:

| Fuel | The number is unknown |
| --- | --- |
| 0 | both cases are `cut` |
| `n + 1` | `zero`, or the successor of another unknown, each at the fuel `n` |

The body runs at the fuel that is left when its constructor is found, and its own matches need one unit. Hence `d + 2`. It is always enough, and not always the least: a body for `zero` without a match needs `d + 1`.

## 3. The four recursions

| Definition | One step | What it tests |
| --- | --- | --- |
| `walk` | draws `x`; `let r := walk k x`; if `veiled x b`, then `r`, else `x` | a nested match in a called definition; a draw with three uses |
| `both` | `both k b &> both k b` | two independent self-calls |
| `once` | `let r := once k b; r &> r` | one self-call that is shared |
| `gated` | draws `x`; `x &> gated k b` | a step that can fail before the self-call |

**Known numbers.** The meaning of the text was listed for all assignments of the draws (`means`), and the search of a generated query counted (`searches`):

| Query | Draws | `true`, `false`, failing | Search at fuel 1 and at fuel 2 |
| --- | --- | --- | --- |
| `walk` at 2 | 5 | 20, 12, 0 | 20 and 12 |
| `both` at 1 | 2 | 1, 1, 2 | 1 and 1 |
| `once` at 1 | 1 | 1, 0, 1 | 1 and 0 |

**An unknown number.** `gated` for the numbers 0 to 3, by fuel (`gated_rows`):

| Number | All draws `true` | All draws `false` |
| --- | --- | --- |
| 0 | `true` from fuel 1 on | `true` from fuel 1 on |
| 1 | `true` from fuel 2 on | fails from fuel 2 on |
| 2 | `true` from fuel 3 on | fails from fuel 2 on |
| 3 | `true` from fuel 4 on | fails from fuel 2 on |

Before that each entry is `cut`. So a real failure can come before the number is known, and it stays.

**Controls:**

* **A cut as a failure** (`cut_isnt_failure`): `gated` at 1 is cut at fuel 1 and `true` at fuel 2.
* **One call for two** (`shared_refused`): the program of `both` provably doesn't follow the text of `once`.
* **One fuel for all** (`no_uniform`): at every fuel `n` some assignment is cut, and has the value `true` at `n + 2`.

## 4. Three traps

* **An open answer isn't counted.** `both` and `once` can end in an unknown bit. The runtime's count reads that as `false`: my first version gave 0 and 2 for `both` instead of 1 and 1. This is the premise `Reads` of step REP96. The queries now look at the result with a match, and the counts are right.
* **A match on a variable replaces it.** In `match x with | true => walk k x | …` the generated branch has `true` for `x`. A text must have the constant there too. The three uses of `x` in `walk` avoid that.
* **A self-call inside a match on something else** (`| true => walk k x`) has a text too, and my first version was proved so. But `#logic_pairing` refuses such a definition (step V13), while the validator accepts it, and the library's test of step V18 allows no new disagreement. So `walk` names the answer before the match. I changed my query, not that test.

## 5. What is not claimed, and what is missing

* **The missing reader rule.** `source%` reads a recursion only at its calls and with unchanged arguments. For `walk` it says "the recursive call must be on the predecessor, with the other parameters unchanged" (pinned). So there is no program that writes these texts and proofs.
* **No count for an unknown number.** The numbers aren't a finite type, so steps REP96's and REP114's world doesn't exist for them. The theorems speak about each assignment. For known numbers the counts are a comparison, and the premises of step REP96 aren't proved here.
* **The fragment.** Recursion on one number, one self-call shape (`walk k …`), bits as other arguments and as result. No `=:=`, no `<|>`, and no mutual recursion.
* **First unmet obligation:** a reader that gives a `Rec` for a definition whose self-call changes an argument, with the proof by the rules.

I propose no change to the generator, a command or a default.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail` (3,606 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 107,036 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP157Client
```

The test file is checked in about 3 seconds on this machine. The three modules are registered as examples, by their own entry files, and the queries have pins of their own under `Audit/pins`. No library module, command, setting or CI file changed.
