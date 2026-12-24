# Report: second bounded step of CA4 (typed translation rules and recursion)

23 December 2026 · Claude for Timothy Barbour · Scope: [the review of CA4A](../REVIEW-CA4A.md), section "CA4B: a bounded recursion proof" · Trace `doc/trace/CA4B.md` · Sources `agda/src/Link/`, `agda/src/Translated.agda`, `agda/src/Controls.agda`, `agda/src/Coverage.agda`

## 1. Answer

**One recursion rule covers the generated `upTo` and `shared`, with no semantic premise about either.** It needs no stronger law than the one of CA4A. A translation is now a typed relation, and one theorem, proved by induction on its rules, gives the one-to-one correspondence.

| Question | Verdict |
| --- | --- |
| Do several variables work, also when they share choices? | **Yes.** Addition is proved for any two lifted numbers. Nothing is asked about how they relate to each other |
| Does the order of two demands matter? | **No** for successful derivations: they correspond, and their final lookups agree. The final lists can differ, and so can the verdict of a search with little fuel (see the correction below) |
| Does recursion need a stronger public law? | **No.** The stop condition did not arise |
| Does the rule refuse a choice that reuses its parent's identity? | **Yes**, and no other use of the rules gets around that |
| Can the evidence be proposed by reflection? | **Yes**, for 31 of 44. The other 13 are written by hand (section 5) |

All 44 declarations of the study now have a proof by the rules. Before this step 7 open declarations had none, and 15 closed ones had only a finite check. **The step ends here, and what follows is Tim's decision** (section 8).

**Correction, 24 December**, after [the review of this step](../REVIEW-CA4B.md). The first version of this report overstated two things. Demand order matters for what a search with a fixed budget can establish: `Orders.agda` has two orders without derivations, of which one is exhausted at fuel 0 and the other is cut. And `derive` was not used for every declaration without a recursion of its own: `coin`, `double` and the five controls are written by hand. No theorem is affected.

## 2. The relation

`Tr Γ τ e f A` says that the lifted computation `f` translates the typed source expression `e`, and that every choice `f` makes for itself lies in the region `A`. There is one rule for each source construct.

- **Premises.** Each rule asks for three kinds of thing: translations of the parts, an equation saying that `f` unfolds as the construct says, and regions that don't meet. For a generated body Agda checks the equation by computing. No rule takes a claim about answers or demands.
- **Regions, not places.** A region is a set of identities. The rules don't mention where the generator puts anything. `Link.Places` applies them at the generator's places, in one separate module.
- **Independent of the examples.** The lifted types and observers have moved from `Kics.Examples` to `Kics.Types`, so the general proofs no longer import the catalogue of programs.

The theorem `open-correct` holds for any lifted arguments and any earlier decisions of the caller:

> to demand part `p` of the result is to demand some part of each variable, and to take a source derivation of `p` from those parts.

The caller owes two premises. Nothing has been decided in the region of `f`, and no argument holds an identity of it. For a closed program `closed-correct` gives the statement `Agrees` that CA3 set out.

## 3. Why recursion needed no new law

The proof fixes one set of decisions and compares what each side reads under it. Under fixed decisions, evaluating the source term gives exactly what can be read from the lifted value. The order of demands plays no part, and two demands on one value are one demand for the joint part. Separation is used at one point only: to show that a source derivation never decides one identity in both ways.

The recursion rule has four equations (zero, successor, choice, failure), translations of the two branches, and a condition on regions: **what one step chooses is apart from everything that later steps may choose.** The two alternatives of a choice may reuse one supply, since only one of them runs.

| Function | What one step chooses | Next call |
| --- | --- | --- |
| `_+_`, `twice`, `weigh` | nothing | inside the left part |
| `upTo` | its own identity | inside the right part |
| `shared` | the supply of its call of `_+_` | inside the left part |

A skipped recursive result adds no choices, and a result that is used twice is demanded once, for the joint part. Both come from the source judgement and not from the rule.

## 4. Controls

| Control of the review | Result |
| --- | --- |
| `upTo (suc failure)` | The demand for the outer successor alone succeeds once, and the source has one derivation of it. There is no whole answer |
| `bind x ⇐ coin inn pair x (upTo (suc x))` | (0,1), (0,0), (1,2), (1,1), (1,0), once each |
| The same with the fields reversed | The transposed bag. The two sides enumerate it in different orders |
| `shared 2` | 0 and 4, once each |
| `upTo 2` with the parent's identity used again | The bag becomes 2, 0. Agda proves that the statement is false, that the premise of the recursion rule is false, and that no translation exists for any region |
| Two orders on independent coins | The lists `[(j,1),(i,0)]` and `[(i,0),(j,1)]` differ, and every lookup agrees |
| One coin in both places | The part off the diagonal can't be reached |
| Skipped demand | Demanding nothing of `failure` succeeds, and demanding a constructor doesn't |

The correspondences come from the rules. The answers are written by hand and checked afterwards.

The fault of CA4A, one supply for all arguments of a call, is still tested. `SharedSupply.agda` now also proves, for the faulty generator, that **no translation relates `freshCoins` to its source term, whatever regions are named**.

## 5. Evidence by reflection

`derive` reads a source term and proposes an element of the relation. It is not trusted: Agda checks the proposal against the lifted program. It covers every construct except recursion, where the choices of one step have to be named. It also needs a certificate for each function that is called, at most two arguments in a call, and a term of bounded depth. The 13 declarations in `Translated.agda` are written by hand: six with the recursion rule, and seven that don't need it. The review asked for one existing declaration. The macro worked for the others without a change, so the table uses it. The accepted fragment has not grown.

## 6. Coverage

`Covered links` is a type computed from the registry, with a row for each declaration about its own source term and program. A row holds the proof itself. The constructor shows the kind of evidence, and each kind asks for its own proof.

| Evidence | Open | Closed | Total |
| --- | --- | --- | --- |
| By the rules only | 11 | 10 | 21 |
| By the rules, and by computing both bags | 0 | 23 | 23 |

Agda refuses a missing row, a row with another name, a row with another declaration's proof, and a finite check for a function. There is a file for each under `agda/test/refused`.

## 7. Limits and cost

- **Not covered:** a match on a pair, recursion over anything but a number, accumulators, and nested pairs. The generator refuses these too, except nested pairs, for which there is no lifted type yet.
- **Not proved:** that `certify` always yields a program with a translation. That is checked for each declaration.
- **Duplicated:** the proofs of CA4A (`Link.Component`, `Caller`, `Double` and `Reuse`) are now a second route to 13 of the closed statements. We kept them, because they were reviewed and the CA5 suggestion refers to `along`.

The new modules are about 2,100 lines, of which the examples and controls are 370. The whole check took 8.4 minutes on four cores, and 3.5 before this step.

| Part of the check | Seconds |
| --- | --- |
| The sources in the main mode, the check on imports, and the refused files | 257 |
| Then at the same time: `cubical` | 223 |
| `cubical-compatible`, with compiling and running | 226 |
| `erased-cubical`, with compiling and running | 247 |
| the faulty generator | 166 |

About 105 of these seconds, in each of the four copies and in the main run, go to the five modules of the induction. In one file they took 7.5 GB, and three modes at once ran out of memory. Divided, no module of the induction needs more than 1.9 GB. We have optimised nothing else.

## 8. Decision for Tim

CA4 as briefed has its theorem for the supported fragment. We recommend **reviewing this step, and then deciding between three things**:

1. **CA5, the comparison with Cubical equivalences**, starting with `along` as the review suggests. This is our recommendation, since the correspondences to compare now exist for every declaration.
2. A wider fragment first: matching on pairs and accumulators.
3. Stopping the study here and writing up what the Lean side can use. The likeliest candidate is the argument of section 3: compare both sides under one fixed set of decisions, and prove separation once.
