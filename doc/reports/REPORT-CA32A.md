# Report: step CA32A (the guide's connector problem for all numbers and every fuel)

28 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA32.md` (PR 1315), CA32A · Trace [`doc/trace/CA32A.md`](../trace/CA32A.md) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` · Sources [`agda/clients/CA32A/`](../../agda/clients/CA32A), [`agda/test/refused/CA32A/`](../../agda/test/refused/CA32A)

## 1. Answer

**The certified call for the guide's connector problem returns exactly the pairs of two nested loops over x + 4y = t.** This holds for all bounds, in the loops' order, each pair once. CA31A had checked it for bounds up to 2.

**The fuel b + c is enough, and less is never enough.** From b + c on the call is exhausted and complete (`finished`). Below it the call is cut, whatever t is (`needs-all`).

**A cut call loses exactly the pairs that ask too many questions.** The search asks "is it m? is it m − 1?" for each draw. So each pair has a number of questions of its own:

| Drawn from 0 to m | Questions |
| --- | --- |
| v, at least 1 | m − v + 1 |
| 0 | m, since it comes free with 1 |

A pair is returned if its two numbers together are at most the fuel, and not otherwise (`every-fuel`, `returned≅`). Nothing wrong is ever returned.

**For the guide's numbers** t = 4, b = 4, c = 2:

| Fuel | Returned | Status |
| ---: | --- | --- |
| 6 and more | (4, 0), (0, 1) | exhausted |
| 3 to 5 | (4, 0) | cut |
| 0 to 2 | none | cut |

(4, 0) asks 1 + 2 questions, and (0, 1) asks 4 + 2, which is all of the fuel.

## 2. The theorems

All are in `CA32A.Exact`, for every t, b, c and fuel, and for every budget k of the solver.

| Statement | Name |
| --- | --- |
| The certified call is the list of the limited loops, with the status "b + c fits into the fuel" | `every-fuel` |
| The same after any decisions that aren't about the two draws | `every-fuel-after` |
| From b + c on: the nested loops, exhausted | `finished` |
| Exhausted only from b + c on | `needs-all` |
| A pair is returned if and only if x ≤ b, y ≤ c, x + 4y = t, and its questions fit. One position for each proof | `returned≅` |
| No pair comes twice | `at-most-once` |
| What a cut call returns is right, and what it leaves out asked too much | `fills`, `too-late` |
| The loop model of CA31A, for all bounds | `certified-loops` |
| The same with 3 and 5 units for a long piece: without connector, and with two units of it | `without-connector`, `two-units` |

**The enumeration is independent.** `filled` has two loops and a product, `x + 4 * y`. The searched program only adds, and has no loop, limit or list.

## 3. How it is proved

1. **`Sums`:** follows the search of `settled (minus t (x + M)) (pair x y)`, where M is any sum of uses of `y`. CA11H's proof covers the one sum y + y. The guide's sums are longer, so the sum is data here. The first use of `y` asks its questions, and all later uses follow without fuel.
2. **`Problems`:** the three generated programs are such problems. Agda compares every supply with the generated one.
3. **`Loops`:** turns the walk of CA10F into loops with a limit, for the answers and for the status.
4. **`Exact`:** joins them with CA31A's `joined-same`, which says that the certified call is the guide's search.

**From CA11H.Exact** come the plan of the proof and the loops `downwards`. Its theorems are about x + 2y, so they couldn't be applied. Its lemmas about lifted numbers and about membership are private and are proved again here, about 70 lines.

## 4. Limits

- **Decisions about the draws themselves aren't covered.** Such a decision removes pairs, and `every-fuel` is false for it. `AboutTheDraws` is the smallest case.
- **The source program isn't mentioned.** The theorem is about what the call returns. That the source `joined` yields the same pairs would need a translation like CA11H's.
- **The bound is on questions and not on time.**
- **The shape is fixed:** two draws, x first, and a price that is a sum of uses of y. A price that arrives at run time is CA32B's.

## 5. Controls

**Closed cases by `refl`,** written by hand: no pieces at all, one kind only, the last pair with its fuel and one less, all pieces and one unit more, a pair found early in a cut search, and the prediction without connector. One more compares both sides of `every-fuel` for b and c up to 2, t up to 11 and fuel up to 5, 648 calls.

**Three refused files,** each with an accepted twin:

- `WrongPrediction`: the guide's changed answer (1, 1) for the problem with connector
- `OneQuestionShort`: `finished` with fuel b + c − 1
- `AboutTheDraws`: the list of `every-fuel-after` with a decision about x

There is no compiled program and no timing. CA31A has both for the same call.

## 6. Recommendation

**Use `finished` and `returned≅` in the guide's explanation of fuel.** "b + c is enough, and exactly enough" is short, and the table of section 1 shows what a cut call may leave out. The guide belongs to CAU1, so nothing is changed there.

## 7. Reproducing this

- The audit: `agda/caf2/run.sh roots $(cat agda/ca32a/roots.txt)`. All five modules are core roots. Inventory: `agda/caf3/inventory/CA32A.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=be9e3a710e05983cd126d2d6187236abf04083e6 agda/scripts/check.sh`. CI runs all of it.
- No assumption is open, and there is no postulate. Trusted: Agda of the study's pin.
