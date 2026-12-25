# Report: step CA13F (the same binder mistake in both translations)

24 December 2026 · Claude for Timothy Barbour · Brief [CA13F](../TASK-AGDA-PARALLEL-502.md#ca13f) · Trace [CA13F](../trace/CA13F.md) · Base `fc304421` (#500) · Sources [`agda/clients/CA13F/`](../../agda/clients/CA13F), [`agda/test/refused/CA13F/`](../../agda/test/refused/CA13F), [`agda/ca13f/`](../../agda/ca13f)

## 1. Answer

**Yes: an expected term written by hand finds such a mistake, at the binder where it was made.** The two queries of CA11H have the terms and the programs that I wrote by hand for them. So the generator that is in use binds them as intended.

**The existing checks at #500 notice such mistakes in these two queries, and miss one in another binder form.** I put faults into `expandBinds`, which both translations use, on copies:

- Three kinds of mistake reach both translations of `change` alike: the outer draw read as the inner one, variables of one type exchanged, and sharing replaced by fresh draws. The registry's check and CA11H's proof that program and source correspond still pass. What notices is CA11H's separate proof of what the search returns. No shared example does.
- A fourth kind passes all 350 existing files. The fault puts a bound variable in place of its reads and forgets that the variables behind it move up. No existing declaration binds a parameter, so nothing meets it. Both translations of `bind x ⇐ t inn bind y ⇐ c inn pair y x` then return b twice, and the registry accepts them. The handwritten term in `Binders` finds it.

**Decision asked of the generator's owner, at the next change of `Lift` or `Reify`:** move the five declarations of [`Binders`](../../agda/clients/CA13F/Binders.agda) and the handwritten terms into the shared examples. Until then these private tests guard them. No change is needed now, and nothing here needs a decision from Tim.

## 2. What is compared, and where

| Boundary | Module | Kind of equality | Can show a fault of `expandBinds` |
| --- | --- | --- | --- |
| The host's elaborated clauses | [`Elaborated`](../../agda/clients/CA13F/Elaborated.agda) | Syntax | No, it comes earlier. It rules out a mistake in the declaration |
| The source term in the registry | [`Reified`](../../agda/clients/CA13F/Reified.agda) | Syntax, for everything that the queries call too | Yes |
| The generated program | [`Lifted`](../../agda/clients/CA13F/Lifted.agda) | Computation, with the place of each draw | Yes, without the source term |
| What the search returns | [`Observed`](../../agda/clients/CA13F/Observed.agda) | Order, multiplicity and status, for finitely many requests | If the answers show it |

**The expectation.** [`Spec`](../../agda/clients/CA13F/Spec.agda) states the two queries in the source language, over the parameters t, b, c and the draws x, y. y is read twice in the sum and once in the result. The fields of the result are x and y. In `change` the guard reads the x that is returned; in `redrawn` it counts up to b again. `Spec` imports the source language alone, and `replay.sh` checks that on Agda's own list of imports. It uses no reader, no generator and nothing derived from their output.

**The expectation is checked too.** A handwritten term could be wrong. [`Meaning`](../../agda/clients/CA13F/Meaning.agda) proves of these terms, for every target and bounds:

- `change` yields (x, y) exactly if x ≤ b, y ≤ c and x + 2y = t;
- `redrawn` yields (x, y) exactly if x ≤ b and *some* g ≤ b has g + 2y = t, with y ≤ c.

That proof is CA11H's, about the generated terms. It applies because the two are the same syntax.

**In the lifted program** a draw is a call at its own place in the supply. `change` has two places, and both reads of x are at one of them. `redrawn` has three. I proved that no choice at one place is a choice at another.

## 3. Mistakes, and the first request that shows them

[`Mistaken`](../../agda/clients/CA13F/Mistaken.agda) declares the mistakes on purpose. The generator, which is right there, then gives the terms and programs that a faulty one gives for `change`. Each term is proved different from the intended one. A request is written t, b, c / fuel; I went through all 715 of size t + b + c + fuel ≤ 9, smallest first.

| Mistake in `change` | First difference in anything a client sees | First difference in the answers of ended searches |
| --- | --- | --- |
| The outer draw read as the inner one | 0, 1, 0 / 0: (0,0) and ended, where the search should be cut | 1, 1, 0 / 1: nothing instead of (1,0) |
| x and y exchanged | 1, 0, 1 / 1: (1,0) instead of nothing | The same |
| The bounds b and c exchanged | 1, 0, 1 / 1: (1,0) instead of nothing | The same |
| Every read a fresh draw | 0, 0, 1 / 1: cut, where (0,0) should be there | 0, 1, 0 / 2: also (1,0) |
| Only the guard's x a fresh draw (`redrawn`) | 0, 1, 0 / 1: cut, where (0,0) should be there | 0, 1, 0 / 2: also (1,0) |
| The sum as 2y + x | 2, 2, 1 / 3: the same two pairs in the other order | None |
| The sum as (x + y) + y | None | None |

The same mistakes in `redrawn` show at 0, 0, 1 / 1 or 0, 1, 0 / 1.

**Agreement of answers is weaker than equality of syntax,** in three ways that Agda checks:

- **Equal bounds hide the exchange of bounds completely.** For every target and bound the two programs are the same lifted value (`equal-bounds`). A test needs bounds that differ.
- **A binder can be wrong where no run can show it.** `bind x ⇐ t inn bind y ⇐ t inn pair x y` and the same with `pair y x` are one program and two terms (`same-program`).
- **A bag hides the order of the choices**, as in the row for 2y + x.

The row "None, None" is a finite test. I didn't prove that the two groupings of the sum agree for every request.

**Demand.** In [`Binders`](../../agda/clients/CA13F/Binders.agda), `ignoring` binds x to a failure and doesn't read it. It has all its answers at the expected prices. `asking` reads x and has none. They differ at the smallest request there is, 0, 0, 0 / 0. An unread draw up to b costs no fuel (`unread`).

## 4. Faults on copies

[`replay.sh`](../../agda/ca13f/replay.sh) puts each patch of [`faults/`](../../agda/ca13f/faults) into a copy. [`survey.sh`](../../agda/ca13f/survey.sh) then asks of each of the 350 existing files whether its verdict is still the right one. Its results are in [`recorded/`](../../agda/ca13f/recorded).

| Fault in `expandBinds` | Existing files that notice, of 350 | What notices here |
| --- | --- | --- |
| `outer-as-inner`: in two nested binds the outer draw is read as the inner one | 6, all of CA11H | `Reified`, `Lifted`, `Observed` and `Binders` |
| `exchanged`: the two draws are read in each other's place | 9: 6 of CA11H, 3 of CA11G | The same |
| `bounds-exchanged`: the bounds read the last two parameters in each other's place | 5, all of CA11H | The same |
| `redrawn-nested`: both draws lose their binder and are drawn at each read | 10: 7 of CA11H, 3 of CA11G | The same |
| `inlined`: a bound parameter is put in place of its reads, and the indices behind it stay | **None** | `Binders.renamed-term` |
| All sharing replaced by marked fresh draws | Refused by the generator, below | |
| The same without the mark `fresh` | Refused by the generator, below | |
| No room made for a restored binder | Refused by the generator, below | |

**The first four.** Most of those files fail because they import another one. By themselves four of CA11H notice: `Closed`, the proof of what the search returns; `Lenient`, by one computed list; and the refusals `ShortOnFuel`, by one row, and `RedrawnForShared`, since under `redrawn-nested` the two queries become one. In CA11G it is `Cases`, by one list. None of these compares syntax, so none says which binder is wrong.

**What stays silent is as telling.** `CA11H.Linked` is accepted on every one of these copies. It proves that the generated program and the generated source term correspond, and they do: both are wrong in the same way. A probe in each fault's [patch](../../agda/ca13f/faults) shows it on the copy. There the registry's check passes, the terms of `change` and `redrawn` are exactly the wrong ones that I wrote by hand, and the programs first differ from the arithmetic at the request in section 3.

**Under `inlined`** the two queries are right, since they bind calls. I also ran the whole of `check.sh` on a copy with this fault and without this step's files. It exits 0, with the compiled parts and the comparison of printed code.

**Rejected earlier.** Three faults never get a program:

| Fault | Diagnostic, at the shared examples | Well-typed fault instead |
| --- | --- | --- |
| Sharing replaced everywhere | "clause 2 of shared … calls itself more than once" | Only in two nested binds: `redrawn-nested` |
| The same, unmarked | "a call that can choose occurs more than once … The call is to coin" | `redrawn-nested` |
| No room made in `expand` | "contractedᴸ is not what is generated for contracted" | `inlined`, also an index that isn't moved |

So the rule for recursion, the check on copies and the registry's recheck each stop one of them. From the code, the last one stops at the recheck's own comparison, which uses the same `expand`: it isn't stopped because the term is wrong.

## 5. Proofs, tests and limits

| Proved for all inputs | Tested on finitely many requests |
| --- | --- |
| Equality of syntax at the first two boundaries; equality of the programs, for every supply and argument; the draws' places apart; the meaning of the two terms; `equal-bounds`; `same-program` | `change` and `redrawn` against the arithmetic, 1,001 requests; the forms of `Binders`, 715 each; the first differences, in this order of the requests |

- **A handwritten term covers the form that it is written for, and no other.** The forms covered are listed in `Spec`: bound to a call, a parameter, a number, a failure or another bind; read by the inner or outer variable or not at all; and with a binder that the host has contracted. Three nested binds, a bound pair and a bind within a recursion's step aren't among them.
- **The faults are mine.** That they are noticed says nothing about the number of faults that aren't.
- **`Elaborated` holds for this version of Agda.** A new one may elaborate the declarations differently and would have to be looked at.
- Nothing was compiled or timed.

## 6. Checks

| Check | Result |
| --- | --- |
| `agda/scripts/check.sh`, clean checkout of `4768d0ee` | Exit 0: all seven parts, 64 sources, 302 clients and refusals. 29 minutes with other work alongside. Since then only documents, records and a comment in `survey.sh` have changed |
| `agda/caf2/run.sh roots`, all twelve modules | All in the compatible core, reaching 55 project modules |
| `agda/ca13f/replay.sh` | Exit 0 in 5 minutes: this step, the imports of the expectations, and the eight faults |
| `agda/ca13f/survey.sh`, five faults | Section 4 |
| Refusals, each with an accepted twin | Four: another variable for the intended one, a fresh draw for a shared one, a silent exchange, a failure that is read |

There were no failures at the baseline.

Replay:

```
agda/ca13f/replay.sh                                 # this step and the eight faults
agda/ca13f/survey.sh <fault> <file>                  # the existing files on a faulty copy
agda/scripts/check.sh
agda/caf2/run.sh roots <each file of agda/clients/CA13F, as clients/CA13F/…>
```

The smallest witness is `CA13F.Reified.change-term`, and the smallest control against it is the refusal `OuterForInner`.
