# Report: step A6 (a case whose branch reads its scrutinee)

doc/TASK-A6.md. All five parts are done, in the brief's order. Trace: `doc/trace/A6.md`. `doc/DESIGN.md` is not edited.

**Result.** `privR`, `privS` and the brief's other three programs pair, through the closed route and the public graph, with soundness and coverage stated of `source%`'s term. The graph of the lifted `privR` at input `n` is exactly `0` and `n` (`h3_sound`, `h3_covers`). The shape the brief left open, a second case on the same variable, is served too.

## 1. Decisions, theorems and tests

| # | What was built | Where |
| --- | --- | --- |
| Z1, Z3 | `predictedOf` decides by `findLimit` whether a program is refined. If not, the prediction starts from the very expression `source%` gave, so targets, types and pins are as before (T5: `refineAll_eq_self`, and a test that the expression is the same object). If so, `refineAll e` is computed to constructors. The kernel accepts the proof about that term as one about `refineAll e` by unfolding. | `Cleap/Meta/PairTarget.lean` |
| Z2 | Two lemmas and their two uses (`carrySnd`, `carryCmpF`). Both generators call them: the closed one (`#logic_pairing`) and the public graph (`#logic_graph_sound`, `#logic_graph_covers`). | `Cleap/Bridge/A6Refine.lean`, `PairGen.lean`, `GraphGen.lean` |
| Z4, Z6 | Refinement carries the variables an enclosing refined case has already put in place (section 3). | `Cleap/Source/CaseRefine.lean` |
| Z5 | `originOf` maps a position back. `originOf_head`: where a position has an origin, the original has the same construct there. | same |
| Z7 | Messages by position (section 4). | `PairTarget.lean` |
| Z8 | `admCertS`, `rootCertS?` and their lemmas removed. Their only users were tests in `R4Tests`. | `AbsSearch.lean` |
| Z9 | One summary per listing (section 5). | `AbsCases.lean`, `NegTable.lean` |

Axioms: `propext` and `Quot.sound` only (pins in `A6Tests`). No `sorry`.

T2: a lifter output written by hand, with the variable's hole where the branch reads the scrutinee, is refused for both `privR` and `privS`. The prediction does not follow the program.

## 2. What Z2 could not carry back

Nothing that a pairing yields. The two halves speak only of what a term derives, so `refineAll_iff` carries both, and every later claim (`graphSound`, `graphCovers`, the claims of `#logic_derive_claims`) is derived from the halves about the original.

Two neighbours were checked, since they read a term's shape:

- **The readable graph** (`graph_iff`) reads the source term directly, never a prediction. It has no rule for a case on a number, refined or not, and says so by name.
- **The pair routes** (`#logic_pair_source`, a public pair, a pair result) do not use this prediction. They refuse a case on a number below a pair, and refuse a control that never reads its scrutinee in the same words. So refinement would not help there.

## 3. The remaining shape: its cause

A second case on the same variable, inside a branch of the first, was refused with the brief's prototype (`hole` against an unreduced `.toRef`). There were two separate things:

1. **The message was a false lead.** `firstMismatch` compared with the roots frozen, so the first unassigned root always looked like the mismatch. With the roots assigned in the order of the terms, the real one shows: the innermost branch predicts the successor of the inner predecessor, and the program has the successor of the outer one.
2. **The real cause is which case decides.** The prototype refined every case that reads its scrutinee, so the inner binding shadowed the outer. The lifter puts the constructor in place at the first case; from then on the variable is that constructor, and the inner branch still reads the outer one. Both have the same meaning, and `refineAll_iff` holds for both.

So the shape is not a missing reduction. It is an instance of Z4: inside the outer branch the variable stands for a binding the pass introduced, which is not to be refined again. `Known` says so. `sameS`, `sameA` and `sameB` (a case on another number in between) pair.

**`PairingLimit` therefore got no new constructor**: no shape is known that refinement leaves refused. `scrutineeInBranch` stays, now as the reason a program is refined and not as a refusal. A nested case that Lean compiles into one match with more alternatives, or a branch that ignores its predecessor, is refused by the table of matchers, as before and equally without refinement (out of scope).

## 4. The trace

The translation no longer keeps a list of entries to search. On a mismatch, the prediction is made again with a mark on each predicted term for the position it was predicted for. A variable's occurrence is marked outside its bound term's mark. The walk to the first mismatch passes the marks, so it knows the subterm by position, and also the occurrence it was read through:

- two equal subterms from one macro, with one source span: the second is named when the second differs (`MutTwin`);
- a bound term used twice: the message names the bound term and the occurrence (`MutOcc`);
- a mismatch inside what one construct predicts (a choice's identifier) names that construct and says "approximate: the smallest enclosing subterm".

An emitted target has no marks. The pinned messages in `PairGenTests` and `V5Emission` changed: each now names the second allocation of the mutant, where it named the first, correct one.

## 5. One summary per listing

`firstFalse_agree` (H4): two environments give a chain the same summary where they agree on the numbers of the entries read up to the first false atom. It is stated across a renaming, so it covers a change of the binders' interpretation. `t6_irrelevant` uses it for every value of an entry that is not read; `t6_relevant` changes the entry of the first false atom and gets another summary.

Within a listing, three roots depend on the chain at the top: `guardAtom`, `guardJoint` and `guardBody` (whose chain is the rest). `listAtX` computes the summary once, when it is first read. A root it excludes has no candidate, so nothing is replayed for it. A proposed candidate is still checked from scratch. `listAtX_eq` proves the listing equal to the separate requests.

A model of the atom inspections for five atoms (the replay of the certificates found left out), with no summary, one per proposal call (step A5), and one per listing:

| Chain | None | Per call | Per listing |
| --- | --- | --- | --- |
| all true | 20 | 10 | 5 |
| the first false | 16 | 6 | 5 |
| the last false | 10 | 10 | 5 |

These are counts of a model, not timings.

## 6. Where this departs from the brief

- **`Cleap/Bridge/NegTable.lean` is edited**, and is not on the brief's list of files. A listing asks each root separately through `RootSearch.find`, so there was no place for a shared value. `RootSearch` gains `requests`, with a default that shares nothing and a law that each request returns what `find` returns. `ofRootSearch` lists through it, and a sum of searches passes it on.
- **The prototype's `refineAll` is replaced** by one that carries `Known` (section 3).
- **No new `PairingLimit` constructor** (section 3).

## 7. The rebuild set

Edited library modules: `Cleap/Source/CaseRefine.lean`, `Cleap/Meta/PairTarget.lean`, `Cleap/Meta/PairGen.lean`, `Cleap/Bridge/GraphGen.lean`, `Cleap/Bridge/AbsSearch.lean`, `Cleap/Bridge/NegTable.lean`, `Cleap/Bridge/AbsCases.lean`; new: `Cleap/Bridge/A6Refine.lean`. The first four are below every generated pairing and public graph; the other three are below every negation table. The runtime (`KicsLean`), the lifter and the source semantics other than `CaseRefine` are not touched.

## 8. Proposals

| # | Proposal |
| --- | --- |
| P1 | Extend the table of matchers to a case on the predecessor, and to a branch that ignores its predecessor (Lean compiles the first into one match with three alternatives). It is now the first refusal a user meets with nested cases. |
