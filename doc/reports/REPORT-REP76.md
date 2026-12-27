# Report: step REP76 (the small agreement proof, generated)

26 December 2026 · Claude for Timothy Barbour · Brief [REP76](../TASK-LEAN-AFTER-867.md) · Base `a5558f9c`, which has [REP67](REPORT-REP67.md) (PR 888) · Lean 4.36.0 · New modules `Cleap/Bridge/REP76Text.lean`, `Cleap/Bridge/REP76Agree.lean` · Tests `Cleap/Tests/REP76Queries.lean`, `Cleap/Tests/REP76Client.lean` · Trace [REP76](../trace/REP76.md)

## 1. Answer

**Yes, for a fixed fragment.** REP67 needed a proof by hand for each query that the generated program is the translation of its source. `agreement% q` now makes that proof from the query's name. The source text comes from the query as well, through the library's reader `source% q`. The kernel checks the result, which holds at every fuel and every supply.

```text
theorem echo_follows : Follows echo.L (ofTm (source% echo)) := agreement% echo
```

With that proof, `Follows.count` gives the count of the search, at every place, positive fuel and budget from the bound on.

**Axioms.** `propext` and `Quot.sound` at most, pinned. The generator, the reader, the library and its commands are unchanged.

## 2. What was built

* **The text** (`ofTm`): the reader's term, in REP35's language.
* **Substitution** (`Raw.known`): where a variable was read by a match, the generator puts its value into the branches. The same is done to the text, once, by a function. It is proved that this changes neither the ways, nor the world, nor the node bound (`given_ways`, `given_world`, `given_nodes`). So the count is that of the query as it was written.
* **Rules** (`Sim`): one theorem for each construct. In the rule for a shared expression (`Sim.bind`) the expression is proved once, and the body for any value in its place.
* **The program** (`agreement%`): it walks the text beside the generated term, applies the rules, and stops at the first place where the two differ, with a message.

**What is trusted.** Lean's kernel. An error in `agreement%` could only make a proof fail. An error in the reader or in `ofTm` would give a proof about another text, which anyone can print and compare with the query. The count of the search would still be right.

## 3. The examples

All queries are new except the last two. `b` is a bit from outside, and those proofs hold for every `b`.

| Query | What it tests | Bound | Count of `true` | Count of `false` |
| --- | --- | ---: | ---: | ---: |
| `echo` | a shared result with a guard and a last match | 7 | 1 | 2 |
| `again` | `x` used below the match that read it | 3 | 1 | 1 |
| `oneDraw` | one draw against itself | 3 | 0 | 2 |
| `twoDraws` | two draws against each other | 7 | 2 | 2 |
| `orInput b` | a last match, and an input | 7 | 3 if `b`, else 1 | 1 if `b`, else 3 |
| `equalInput b` | an input in a guard, no last match | | refused by `reads` | |
| `wrongMatch` | a last match on the wrong variable | | refused by `reads` | |
| `equalRead`, `selfDiffers` | from REP67, proved by hand there | | agreement only | |

The client states the counts of `echo`, `again`, `oneDraw` and `orInput` as theorems. Those of `twoDraws` in the table are the ways of its source. The runs at one place agree (`runs`).

## 4. What is refused, and where

| Change | Agreement | Where it is refused |
| --- | --- | --- |
| **Another sharing point**: the text of `twoDraws` for `oneDraw`, or the reverse | false | `agreement%` names the construct. No other proof exists either (`other_sharing`) |
| **A misplaced last match**: `wrongMatch` reads `x`, and its result is `y` | true, and proved | the check `reads` on the text. The search shows 0 and 4 where the source has 2 and 2 |
| **Another world** | doesn't speak of a world | the count. The world is computed from the text in the statement of `Follows.count`. With another one the counts are 4 for 2, or 1 for 2 (`other_world`) |

So agreement alone isn't enough for a count. It protects sharing, and only sharing.

## 5. What is still done by hand

* For a query in the fragment: nothing for the agreement proof.
* For a count: `by decide` for `reads` and for the numbers, and a budget of at least the bound.
* For a query without a last match: the user has to write one.

**Cost.** Measured once on an otherwise idle machine with 4 cores, as the mean of 20 kernel checks. This is an indication, not a benchmark.

| | Generated here | By hand in REP67 |
| --- | ---: | ---: |
| Lines for each query | 1 | 2 to 3, and a text of 1 to 2 lines |
| Kernel time, `equalRead` | 20 ms | 4 ms |
| Kernel time, `selfDiffers` | 17 ms | 5 ms |
| Kernel time, `twoDiffer` | 26 ms | 7 ms |
| Distinct subterms, the same three | 559, 551, 675 | 312, 426, 476 |

The kernel time of the seven new proofs is between 14 and 36 ms. The two bridge modules have 515 lines together.

## 6. Where it stops

* **The first obstruction is the numbering of draws.** The generator numbers the branch for `false` before the branch for `true`, and the operands of `<|>` and `=:=` before the operator. REP35's language does it the other way round. The order makes no difference if at most one branch has draws, and the operands none. Otherwise `ofTm` gives no text (`bothBranches`, `drawBelow`). The check is needed: without it the text would not agree (`both_differs`). A language that numbers like the generator would remove this limit, but the theorems of REP35 about names would have to be proved for it again.
* **The library's reader** takes no match directly on another match. Such queries need a name for the inner one. REP67's `orElse` and `bound` are of this kind.
* **Bits, no calls, no recursion**, and at most one input, as in REP67.
* **No theorem about all queries.** Success is seen for each query when it is compiled, and a failure is a compile-time error.

**Surprise:** the numbering of the first point. REP67's examples didn't show it, since their draws come first.

I propose no change to the library.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,687 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 85,937 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP76Client
```

The four modules are registered as examples, by their own entry files. The generated queries have pins of their own under `Audit/pins`. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.
