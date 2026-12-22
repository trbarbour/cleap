# Design note: occurrences written by the lifter

22 December 2026 · Step V22.4 (`doc/TASK-V22.md` W5, W6) · For the class of `List.filter` only · A proposal: nothing here is built

## 1. The requirement

A change of production must rest on a statement about what the unit runs. The theorems of step V21 are about supplied occurrences, and a reader ties those to the unit (`doc/BOUNDARY-G3.md`). A reader works from the finished body. If something was discarded or merged before that body was written, no reader finds it, and reading twice doesn't help.

So the direction is reversed. The lifter writes the occurrences first, as a typed term, and the unit is generated from the term. Then the question "does the data describe the unit?" becomes "does the generator write what the term says?", which is smaller, and is the same question for every unit.

## 2. The representation

`Occ Γ Δ τ` is a term of type `τ`, over bound results `Γ` and bound delayed computations `Δ`. The two contexts are separate, so a term can't read a delayed computation as a result, or run a result.

| Form | Meaning | Type |
| --- | --- | --- |
| `call d` | Invoke the recursion on the tail, giving it the supply at site `d` | list |
| `ask a` | Invoke the predicate on the head, giving it the supply at site `a` | Boolean |
| `bind c e` | Compute `c` once, and name its **result** in `e` | that of `e` |
| `delay c e` | Name the **computation** `c` in `e`, without computing it | that of `e` |
| `read i` | The `i`-th bound result | that of the result |
| `run i` | Compute the `i`-th delayed computation, now, once more | that of the computation |
| `select c e₁ e₂` | Compute `c`, then the one continuation it selects on each path | that of `e₁` and `e₂` |
| `op f x̄` | A pure operation `f`, over the head only, on results | that of `f`'s result |

There is no form for a call inside a function handed to an unknown callee, for a supply that isn't a literal site, or for an application that has a supply and lacks its value. What can't be written is refused where the lifter would have to write it, by name.

Sites are allocated where the lifter writes `call` and `ask`. One written call has one site.

## 3. Its interpretations

There are two, both total functions on the term.

- **Its value** `⟦e⟧`, given the level, the matcher and the predicate. `bind` and `delay` have one value. This is `Body.den`.
- **Its runs** `Runs e π c`: on the path `π`, the term executes the call `c`, with the address of its occurrence. `bind` contributes its computation's calls once, `delay` none, and `run i` those of the `i`-th delayed computation, each time. This is `V21Occ.Runs`.

The statements, of which S1 to S3 are proved in step V21 for the present data, with `select` in tail position:

| # | Statement |
| --- | --- |
| S1 | If each site is used at most once along each path of `e` (decidable), then on one path each supply is given to one occurrence |
| S2 | Then independent calls of the recursion have disjoint supplies, for every fuel, supply, predicate and list |
| S3 | The recursion depends on the predicate only at the runs of `ask` |
| S4 | The unit's `cons` equation is `⟦e⟧` |
| S5 | Reading the generated unit gives `e` back: `read (emit e) = e` |

S4 is checked by the kernel for each unit. S5 is checked by the command for each unit; it is a computation, and not a theorem.

## 4. Generating the unit

`emit e` writes the body: a `let` for `bind`, a `let` of a function of `()` for `delay`, the matcher's application for `select`, and the site of the step's supply for each digit. It reduces nothing, shares nothing and drops nothing: an unused `bind` is written as an unused `let`. The unit's declaration has `emit e` as the arm, and nothing else writes that arm.

The alternative is a declaration whose arm *is* the interpreter applied to `e`. Then S4 holds by definition and `emit` isn't needed. The cost is that every present reader, equation lemma and emitter that reads a unit's body would meet the interpreter there. I recommend `emit`, with S4 and S5 checked.

**The present reader becomes the second opinion.** `readBody` works from the finished declaration and knows nothing of `e`. Its result must be `e`. A difference refuses the exception, and reports both terms. An omission in one is then found unless the other omits the same thing.

**The lifter's record** (`SiteRec`, `LiftSummary`) is computed from `e` for these units, not kept beside it. Otherwise there would be two accounts of one lift.

## 5. What stays trusted

1. **That `e` is the source's meaning.** The lifter reads the source and writes `e`. A lifter that wrote one `call` for two source calls would give a well-behaved unit of the wrong program. This is the trust that translation has everywhere (D34), and paired theorems are the check on it.
2. **That `emit` writes what `e` says**, as far as the second reader doesn't show it.
3. **The run count of what `e` names:** the matcher and the fuel level. Their equations are compared as written (`V21Exact.exactly`). Those of a matcher could be generated the same way later.
4. **That Lean's declaration and its compiled code keep the bindings written.**

An omission before the body is written is no longer in the list, except through 1.

## 6. Conditions for a change of production (W6)

1. **One procedure decides.** It returns either evidence for the exact unit or a typed refusal, and production and the comparison both call it. The evidence holds the unit's name, `e`, and the proof of the obligation on `e`; its type names all three.
2. **It discharges G3 only.** Every other check runs, whether or not G3 is discharged, and reports. A test has a body that fails G3 and another check: with the exception granted, the other refusal is still the outcome and is still printed.
3. **It fails closed.** A limit of the analysis, an operation it doesn't know, an unexpected instance, a second reading that differs, or a missing record leaves the refusal as it is, with its reason.
4. **The evidence is made for the unit as it is now.** Evidence from another module is accepted only by its type and the unit's own current term, never by name.
5. **The regressions stay:** a discarded argument, a call hidden in a digit, a matcher and a fuel level that run twice, another unit's theorem, and a table of operations changed under the same occurrences.
6. **Order.** First the representation in comparison mode, with S5 checked on every unit of the class. Then the switch, in a change of its own.

## 7. Questions, and what was decided

| # | Question | Recommendation |
| --- | --- | --- |
| Q1 | Is the unit's arm written by `emit`, or is it the interpreter applied to the term? | `emit`. It keeps the bodies as they are for the present readers |
| Q2 | When the two readings differ, is that a refusal of the lift or only of the exception? | Only of the exception, reported. The unit then stands as it does today |
| Q3 | Does `List.zipWith`'s class come in the same step? | No. `List.filter` first; `V22Zip.Step` shows that the second needs a call with two supplies and a selection that binds two fields |
| Q4 | Should the lifter's record name a returned function by its call? The lifter was outside step V22, so the validator still compares callees, and the call's identity is computed beside it | Yes, in the step that changes the lifter for this. It is one more field in `FnBaseRec.ret` |
| Q5 | The change touches `Lift.lean` and `CaseTree.lean`, near the root. Alone in its round, or first in one? | First in one |

**Decided on 22 December**, after `doc/REVIEW-I11-V22-A7-P21-G12-M6.md` section 2: as recommended, all five. With three additions: the encoding of a call with two supplies and of a selection that binds two fields is written down before the interface is fixed (Q3); the record keeps the origin of an argument that is returned unchanged (Q4); and a run has an address through the delayed computations it is inside, so that S1 is stated on runs (`doc/TASK-V23.md` W3, W4). `doc/TASK-P22.md` carries Q4. The change to the lifter itself comes after V23's comparison, first in its round (Q5).
