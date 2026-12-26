# Report: step REP67 (the count of a generated query from its source)

26 December 2026 · Claude for Timothy Barbour · Brief [REP67](../TASK-LEAN-AFTER-811.md) · Base `01be3ec8`, which has [REP35](REPORT-REP35.md) and [REP55](REPORT-REP55.md) (PR 816) · Lean 4.36.0 · New module `Cleap/Bridge/REP67Agrees.lean` · Tests `Cleap/Tests/REP67Queries.lean`, `Cleap/Tests/REP67Client.lean` · Trace [REP67](../trace/REP67.md)

## 1. Answer

**Yes. A client can state the count of a query that `@[logic]` generated, without running it.** The client supplies one proof: the generated program is the translation of a source text, at every fuel and supply (`Agrees`). Then the count of the source is the count of the search (`Agrees.count`).

* **The premises** are that proof, positive fuel, and a budget of at least the bound computed from the text. No premise is about a run.
* **The last demand is part of the query.** If nothing reads the result, the user writes `match … with | true => true | false => false` in the query, and the source text has it too. The bound and the world are those of the program without it.
* **Uniform in a public input.** `orElse b` and `bound b` take a bit from outside. Agreement and count are proved for every `b`, every place in the supply, every positive fuel and every budget from 7 on.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. How much is by reduction

| Statement | Status |
| --- | --- |
| The search of a lifted program is that of its reference program (`searchAt_ref`) | proved for every lifted type, program, fuel and budget |
| The count of a program that agrees with a source (`Agrees.count`) | proved for every source of REP35's language |
| Agreement of a query with its source | proved **for each of the eight queries**, uniform in fuel, supply and the input bit. The proof uses REP31's lemmas about generated matches, and the rest is reduction |
| The number of ways in the source | computed from the source text, for each value and each input bit |

So the numbers below come from a closed source text by reduction, and hold for all fuels, supplies and large enough budgets by a theorem. There is no theorem that the generator is right for every query.

## 3. The counts

| Query | Last step reads the result | Bound | Count of `true` | Count of `false` |
| --- | --- | ---: | ---: | ---: |
| `equalRead`: `(x =:= y) &> y`, with a last match | yes | 7 | 1 | 1 |
| `selfDiffers`: one draw against itself | yes | 3 | 0 | 2 |
| `twoDiffer`: two draws against each other | yes | 7 | 2 | 2 |
| `replaced`: `y`, with a last match, beside an unread `_x` | yes | 7 | 2 | 2 |
| `orElse b`: a coin chooses between a new bit and `b` | yes | 7 | 3 if `b`, else 1 | 1 if `b`, else 3 |
| `bound b`: `(x =:= b) &> (x and y)` | yes | 7 | 1 if `b`, else 0 | 1 if `b`, else 2 |

**Sharing against independence.** `selfDiffers` and `twoDiffer` differ only in the second draw. The source with two draws can't be used for the query with one: agreement is refuted (`wrong_source`), because it would give 2 ways where the search finds none.

**The answers are bits.** Each answer that is counted is the generated value `false` or `true` itself (`Agrees.closed`).

## 4. The misplaced match

`misplaced` is `match x with | true => y | false => y`. It ends with a match, and it agrees with its source. But the match reads `x` and the result is `y`.

| Program | Count of `true`, `false` in the source | What the client sees |
| --- | --- | --- |
| `equalOpen`: no match | 1, 1 | **0, 2** |
| `misplaced`: the match reads `x` | 2, 2 | **0, 4** |
| `replaced`: the match reads `y` | 2, 2 | 2, 2 |

The check `settled` on the source refuses the first two. And `misplaced` agrees with **no** source whose last step reads the result (`misplaced_never`), so `Agrees.count` can't be used for it by a wrong choice of the text.

## 5. Where it stops

* **The first obstruction is the agreement proof.** It is written by hand for each query. The text must follow what the generator made, not only what the user wrote. Where `x` was read, the generator replaces it by its value, and the text must too.
* **Recursion and calls are outside.** REP35's language has neither. A recursive query over a public number draws at places that depend on the fuel, and it isn't tried here.
* **The world is chosen by the client.** In a world with a second draw, the shared query counts 4 instead of 2 (`wrong_world`). The theorem gives the right world, and the types don't enforce it.
* **Too few nodes, or no fuel** (`too_small`). With four nodes one way of `orElse true` is missing. Without fuel `equalRead` has no answers.
* **Bits, and one round**, as in REP55.
* **Trusted:** Lean's kernel, and `Raw.outcomes` as the meaning of the source. The generator isn't trusted for these queries, because agreement is proved about the program that it made.

**Surprises:** none.

I propose no change to the library.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,569 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 83,582 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP67Client
```

The three modules are registered as examples, by their own entry files. The generated queries have pins of their own under `Audit/pins`. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.
