# Report: step CA21N (separate draws, derived from the source)

26 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CA21.md`](../TASK-AGDA-CA21.md), CA21N · Trace [`doc/trace/CA21N.md`](../trace/CA21N.md) · Base `c48309a` · Sources [`agda/clients/CA21N/`](../../agda/clients/CA21N), [`agda/test/refused/CA21N/`](../../agda/test/refused/CA21N)

## 1. Answer

**A check on the source term alone can tell that two draws share no key, and it is proved right for every program that translates the term.** `split` reads the source expression. If it says yes, the search tree of the pair is that of two trees one after the other, with one fixed right tree and no common key.

The proof uses the study's landed translation relation, `Link.Translate.Tr`, and says nothing about where the generator puts its supplies. For a generated program the verdict is found by `refl`, also for bounds that are variables.

- **Accepted:** CA10F's `loose` for every bound, and a second generated program `wide` with two bounds, a shared binding and a computed argument.
- **Refused, rightly:** the dependent triangle, one draw under two names, and two draws that read the same open argument of their caller.
- **Refused although no key is shared:** a pair under a choice, and other terms that the check doesn't go through. A client then runs the ordinary search.

## 2. The check

**Which variables reach a result.** `uses e` marks them, and `loud e` says whether `e` can make a choice of its own. A binding or an argument that the rest doesn't use counts for nothing.

**From which draws a value can come.** `split` goes through bindings and calls down to a pair. Each binding and each argument is numbered as a draw of its own. For every variable the check keeps the set of draws that its value can have keys of: its own, if the bound term is loud, and those of the variables that this term uses. At the pair it says yes if the two fields have no draw in common.

**The caller's part.** For an open term the caller says of each variable which draws its value can have. A plain number has none. The same source `beside x = pair (upTo x) (fresh (upTo x))` is accepted for a plain number and refused for an argument that was drawn.

## 3. The contract

For every translation `t : Tr Γ τ e f A` and all lifted values `γ` of the variables:

| Statement | Name |
| --- | --- |
| A key of the program's value lies in the region `A`, and then `e` is loud, or it lies in the value of a variable that `e` uses | `origin` |
| For a plain number as the argument, every key lies below the supply | `only-below`, `loose-below` |
| If `split` says yes, the program's value is a pair that stands there without a search, and its fields share no key | `parted` |
| So its tree is that of the two fields' trees in turn, and these are separate | `certificate` |

`parted` has three hypotheses about the caller. The regions of the draws met so far are apart from each other (`Own`), the values hold only keys of the draws that were said (`Holds`), and the program's own region is new (`Foreign-to`). For a closed program and plain numbers all three are met without a condition (`one-number`, `two-numbers`).

**Every translation counts, not only the generated one.** The theorem goes by induction on `Tr`, whose rules already ask that the parts of a pair, a binding and a call choose in regions that are apart. Its places are never looked at. The generated programs come in through their translations, which `derive` makes and Agda checks.

**The existing family.** `loose-trees` gives the separation of CA19L's two trees for every bound. It has the form that a product of two independent searches needs.

## 4. The client

`by-source` gives every first number the same limit for the second one. After a yes it searches the second number once. After a no it searches it again for each first number. `client-right` says that both give the result of searching again, whatever the verdict, for all limits and earlier decisions.

This client is small on purpose, and it uses nothing that hadn't landed at the base. I made no timing and claim no speed.

## 5. Cases that separate

All are closed and hold by `refl` in `Controls`, with bound 1.

- **A captured argument.** The two draws of `beside` have sibling supplies. If the caller drew the argument, both fields still have its key (`shared-key`). Searching the second one once gives 9 pairs where the search gives 5. So supplies alone don't show independence of an open program.
- **A dependent bound.** For the triangle, searching once gives 6 pairs and the search 3.
- **Repeated keys in one field.** In `wide` the first field is `x + x` and has the key of `x` twice. That does no harm, and it is accepted.
- **One tree or a family.** If the right tree depends on the left value, the keys can be apart and still no single tree does for all left answers (`no-one-tree`). The certificate excludes that, since its right tree is given before any left answer.
- **Two wrong checks.** Comparing only the fields' own draws accepts the triangle. Comparing the variables by name accepts `bind y ⇐ x inn pair x y`, and it refuses `loose` without need.

**Six refused files**, each with an accepted twin: `DependentBound`, `CapturedArgument`, `TwoNames`, `UnderChoice`, `SearchedOnce`, `OwnDrawsOnly`.

## 6. Limits

- **The fragment** is any nesting of bindings and calls that ends in a pair of numbers. The fields, bound terms and arguments can be any source terms, recursion included. A pair that comes from a choice, a recursion or a variable is refused.
- **The check can be too strict.** It counts what a variable could hold, and not what is demanded. A recursion that has a variable in a branch that never runs still counts it.
- **Two fields only.** Three independent draws need a source type that the study doesn't generate.
- **The check is a function in Agda, and not a part of the generator.** A client has to give the source term. That the term belongs to the program is what the translation says.
- **The environment is the caller's claim.** The verdict is worth nothing if `Holds` is false (`false-claim`).

## 7. Recommendation

1. **Take independence from `split` and the translation.** One proof covers all programs, where a proof over supplies has to be written for each.
2. **Ask for `Holds` at every open call,** and never judge an open program by its supplies.
3. **Next,** the verdict could be computed where the generator registers a program, next to its translation. A client could then choose the product without being told.

## 8. Reproducing this

- The audit: `agda/caf2/run.sh roots clients/CA21N/{Origin,Split,Programs,Certified,Client,Controls}.agda`. Inventory: `agda/caf3/inventory/CA21N.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=c48309a1e6ad5744a1ea54d5d133a3edde6903cf agda/scripts/check.sh`.
- Trusted: Agda 2.8.0.2 of the study's pin with `--safe --cubical-compatible`, and that the registry gives the source term which its declaration stands for. The generator's output is checked against that term. No program was compiled for this step.
