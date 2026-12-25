# Report: step CA14C (which programs that draw bits count models)

25 December 2026 · Claude for Timothy Barbour · Brief [CA14C](../TASK-AGDA-AFTER-528.md#ca14c) · Review [through #553](../REVIEW-AGDA-THROUGH-553.md) · Trace [`doc/trace/CA14C.md`](../trace/CA14C.md) · Baseline `996a0f86` · Sources [`agda/clients/CA14C/`](../../agda/clients/CA14C), [`agda/test/refused/CA14C/`](../../agda/test/refused/CA14C), [`agda/ca14c/`](../../agda/ca14c)

## 1. Answer

**A program counts models if it draws a fixed row of bits, each once under a key of its own, and tests afterwards.** The keys must be distinct, and none may have been decided before. For such a program with a conjunction of equalities and disequalities, these are proved in the verified core for every number of bits:

- **The successful paths are the satisfying rows, one to one.** The row that a path returns is the label.
- **The order agrees too.** With fuel for every draw, the search returns the list of models, `false` first, and is exhausted. No permutation is needed.
- **With any less fuel the result is empty and cut**, whatever the condition says. There is nothing in between.
- **Returning only some of the bits keeps the count.** A visible row comes back once for each way to complete it to a model, and these numbers add up to the number of models.

**Each hypothesis is needed for the count or the status.** Section 4 has a small counterexample for each one dropped. That doesn't make this the largest class of such programs.

**A later solver must list each satisfying row exactly once, and no other.** Then a client gets the same occurrences and the same number. It gets the same outcome only if the solver also keeps the order, and if the fuel is compared with the number of draws. No solver is given or used here, and nothing of CA13H.

## 2. The fragment and its two meanings

A program has a number `n` of bits, `n` keys, a list of atoms and a function that makes the result from the row. An atom says that two terms are equal or unequal. A term is a bit of the row or a constant.

`program` is the tree: `n` choices, then one test after the other, then the result. `models` knows no tree, key, decision or fuel. It writes all rows, `false` first, and keeps those that pass. What passing means is `Sat`, a product of equations between bits. The Boolean test that both use is proved against it (`reflect`).

## 3. What is proved

| Statement | Name |
| --- | --- |
| **A derivation of the row ρ is the same as a proof that ρ satisfies the conjunction** | `Paths.row-paths` |
| So all successful labelled paths match all satisfying rows | `paths≅models` |
| For any returned function: one path for each satisfying row with that result | `result-paths` |
| For any keys and any earlier decisions: the rows that also keep to the decisions | `all-paths` |
| `models` has each satisfying row at one position, and no other row | `models-once` |
| **From fuel `n` on, the search returns `models` in order, and is exhausted** | `Order.ordered` |
| **Below fuel `n` it returns `[]` and is cut** | `short` |
| A visible row's paths match the hidden rows that complete it | `Project.visible-paths` |
| **The copies of a visible row are counted over the hidden rows** | `answer-copies` |
| Those counts add up to the number of models | `model-total` |

`all-paths` has no hypothesis. It is the strongest form, and shows what the hypotheses are for: with distinct open keys every row keeps to the decisions, so that condition disappears (`fits`).

## 4. Controls

| Case | What happens | Name |
| --- | --- | --- |
| One condition on two bits | Both models at fuel 2. Nothing, and cut, at fuel 1 | `at-two`, `at-one` |
| No variables | One row and no draw. Fuel 0 is enough, for a true and for a false condition | `nothing-drawn` |
| A contradiction | No model. The search is exhausted at fuel 2 and cut at fuel 1 | `contradiction-search` |
| Only the first bit is returned | Without a condition each value comes twice | `free-copies`, `counted` |
| An unused draw is dropped | The same values once each, and one unit less fuel is needed | `undrawn-answers`, `undrawn-fuel` |
| A key is used twice | Two of four models have no path, and fuel 1 is enough | `twice-search`, `lost-model` |
| A branch is duplicated under a key of its own | Every row comes back twice, by different paths | `two-paths` |
| A key was decided before | Only the models with that bit remain | `half-the-models` |
| A test between the draws | One example keeps its whole result at full fuel. If the early test always fails, fuel 1 is enough where the program here needs 2 | `early-late`, `early-status` |

**A contradiction says nothing about the status.** A solver that finds no model knows that no fuel will bring an answer. The search can still be cut.

Five refused files each have an accepted twin before the refused line: `RepeatedKey`, `DecidedKey`, `ShortFuel`, `WrongOrder`, `DroppedCopies`.

## 5. The contract for a solver

A solver takes the number of bits and the conjunction, and returns a list of rows.

| The solver supplies | The client gets, with distinct open keys and fuel for every draw | Name |
| --- | --- | --- |
| `Exact`: each satisfying row at one position, and no other row | The same occurrences for any returned function, and the same number of them | `same-bag`, `same-number` |
| `InOrder`: the same list as `models` | The whole outcome: values, order and status | `same-outcome` |
| `InOrder`, and the client compares the fuel with `n` | The outcome at every fuel | `same-at-every-fuel` |

`InOrder` gives `Exact` (`in-order→exact`). The converse fails: the reversed list is exact and out of order (`reversed-exact`, `reversed-out-of-order`). A solver that gives one row for each visible value isn't exact, although its visible values are all right (`representatives-lose`, `not-exact`).

**The rows must be complete before anything is hidden.** A solver that never saw an unused bit has to be told of it, or its counts are too small by a factor of two for each such bit.

**What the study of an actual solver must show** is therefore `Exact` for its rows after readout, or `InOrder` if the outcome is wanted. If its variables have another order than the draws, it owes the matching of the two orders as well.

## 6. Comparison with truth tables

`agda/ca14c/models.py` draws 60 programs with up to four bits from a fixed seed. Its account writes the truth table in Python and has no tree and no search. Agda computes 630 equations by `refl`: the models, the search at up to three fuels, the projected answers, and the number of completions of every visible row.

For repeated and decided keys it also compares the search with the rows that keep to the decisions. There the least fuel is the number of different keys that are still open. That number is tested here and not proved.

After a trial merge with `main` at `f6686a4`, the roots, the refusals and the comparison gave the same results. Each root then also reaches `Kics.Outcome`, which `closure.txt` has to list when the branch is brought up to date.

Four accounts that are wrong in one respect were refused: a disequality read as an equality, the other order, a hidden bit with one value only, and equal visible rows counted once.

## 7. Trust and limits

All six modules are **verified core** ([Architecture](../ARCHITECTURE.md#agda-audit-classes-and-strictness)). There is no executable support, and none reaches `Agda.Builtin.Strict`. Each was checked as a root from no interface files, in a copy without the Cubical library. Each has exactly the options `--safe --cubical-compatible`, with warnings as errors. There is no postulate and no new assumption. They import `Kics.Base`, `Kics.Bag` and `Kics.Runtime`, and nothing of another step.

- **Proofs:** section 3 and the theorems of section 5. **Model tests:** sections 4 and 6. **Measurements:** none.
- **A fixed prefix of draws only.** A program that draws more bits after one value than after another isn't covered. There a path fixes some bits only, and stands for several rows.
- **Conjunctions of two kinds of atom.** The path theorem uses nothing else about them than that their test chooses nothing. Other tests of a whole row would need their own version of `reflect`.
- **The result is a function of the row.** One that draws again isn't covered.
- **`models` takes 2ⁿ steps.** It is a specification and not a method.

## 8. Reproducing this

- The replay: `nix-shell agda/toolchain.nix --run 'python3 agda/ca14c/models.py'`, under half a minute. CI doesn't run it.
- The audit of the roots: `agda/caf2/run.sh roots` with `clients/CA14C/` and each of `Program.agda`, `Paths.agda`, `Order.agda`, `Project.agda`, `Contract.agda`, `Controls.agda`.
- The whole pilot check: `agda/scripts/check.sh`.
- The smallest witnesses: `Controls.at-two` and, for a dropped hypothesis, `twice-search`.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.

## 9. Recommendation

1. **Accept `Exact` and `InOrder` as the contract** for the study that connects a solver.
2. **Keep the row until the end.** Project after the models are listed, and never before.
3. **Report "no model" and the search's status separately**, unless the fuel has been compared with the number of draws.
4. **Treat draws that depend on earlier values as a new question**, about regions of rows and not about single rows.

No decision of Tim's is needed for this step to land.
