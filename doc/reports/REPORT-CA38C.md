# Report: step CA38C (how many earlier answers are needed?)

1 January 2027 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA38.md` (PR 1701), CA38C · Trace [`doc/trace/CA38C.md`](../trace/CA38C.md) · Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3` · Sources [`agda/clients/CA38C/`](../../agda/clients/CA38C), [`agda/test/refused/CA38C/`](../../agda/test/refused/CA38C), [`agda/ca38c/`](../../agda/ca38c)

## 1. Answer

**Two answers don't always suffice, but one answer to each draw does.** The chain is CA35C's: x up to b, y up to x, z up to y. The request is "this draw isn't v", after any old answers. If any list of new answers leaves the wanted rows, however long, then a short one does (`one-each-is-enough`):

| The draw in question | New answers that are enough |
| --- | --- |
| x | 1 |
| y | 2: one to x, one to y |
| z | 3: one to each draw |

This is proved for every bound b, every v and every list of old answers.

- **The separating case is the smallest one there is:** x up to 1, no old answers, "z isn't 0". Only the row (1, 1, 1) is left, and it takes "x is 1", "y is x" and "z is y". No two answers do it (`all-needed`).
- **A new decision** covers lists of any length. CA37C's refusals for x and y turn out to hold for all lists. For z it tries the lists of three.
- **All lists that say a request give the same outcome at every fuel** (`one-outcome`), not only the same full rows.

Nothing is installed.

## 2. Why one answer to each draw

**What has to go from a draw has one of two shapes:** one number, or all numbers under a bound.

- **From the draw in question,** v has to go.
- **Going back,** a branch has to go if its next draw would be left with nothing. The numbers of such branches again have one of the two shapes (`empties-right`). A draw up to m offers nothing but 0 as long as all its questions are answered no, so those m are the numbers under a bound. After a yes it offers one number, and then the shape is moved along.
- **One answer takes a shape out of a draw,** if any answers do (`one-answer`). For one number this is CA37C's theorem. For the numbers under a bound it is "yes" at the depth where the longer list says its first yes.
- **Draws behind the one in question** keep all their numbers, so they need no answer.

The step from equal lists of rows to equal draws is `stage`: two loops with equal rows, each row with its turn's number, have the same turns and the same rows in each.

## 3. Full rows or every fuel

**The request is about full rows,** as in CA37C. But two lists with the same rows leave the same open questions in every branch that is left. So the search has one outcome with either, at every supply, target and fuel, also where it is cut (`same-outcome`).

There is still no claim that a cut search stops where a search with a filter would. No guard is used anywhere: a positive result is the plain search with more names.

## 4. The decision

- **`decide-any` asks CA37C first,** so its answers and outcomes stay (`as-before`).
- **Where CA37C refuses,** x and y are done. For z, the (2b)³ lists with one answer to each draw are compared with the wanted rows.
- **A refusal is a proof** that no list says it (`Not-by-any`): any length, any draws, any depths, repeated or contradicting answers.

CA36C's 73 lists of old answers, x up to 2, v from 0 to 3, for the draw z (`Count`):

| | At most two answers | Three | No list |
| --- | --- | --- | --- |
| CA37C | 159 | 16 by its model, 117 more left open | |
| now | 159 | 16 | 117, each with a proof |

**A separate Python model** takes all old answers to all three draws and compares with all lists, for bounds up to 3:

| x up to 3, requests | None works | No new answer | One | Two | Three |
| --- | --- | --- | --- | --- | --- |
| x | 10,206 | 45,198 | 23,328 | 0 | 0 |
| y | 15,741 | 37,584 | 23,976 | 1,431 | 0 |
| z | 21,391 | 35,788 | 18,429 | 2,517 | 607 |

No request needs more than one answer to a draw.

## 5. Limits

- **This chain and one exclusion.** The argument about shapes would go on for a longer chain, one answer for each draw. That isn't proved here.
- **Two exclusions at once** aren't one of the two shapes, so nothing is said about them.
- **`decide-any` compares whole lists of rows.** That is fine for closed cases with x up to 2. It wasn't compiled or timed.
- **Two refused files,** each with an accepted twin: `TwoForThree` and `StillRefused`.

## 6. Reproducing this

- **File roles:** `Shapes` has the two shapes, `Stage` the lemma on loops, `OneDraw` the one answer, `Needed` the theorem, `Fuel` the outcomes and `Decide` the decision. `Controls` and `Count` are computed cases, and no module of the core imports them. The refused files use `Controls`. `Count` takes about 35 seconds.
- **The audit:** `agda/caf2/run.sh roots $(cat agda/ca38c/roots.txt)`. Inventory: `agda/caf3/inventory/CA38C.tsv`. A copy of `Count` with 15 for 16 is refused, so that check runs.
- **The model:** `python3 agda/ca38c/model.py`, by hand, about 30 seconds. Its output is in `agda/ca38c/recorded.txt`. CI doesn't run it.
- **The study's whole check:** `CLEAP_AGDA_BASE=ee6f58ca95016c5ff6ebb078d4919f7ee78657e3 agda/scripts/check.sh`. CI runs all of it.
- No unresolved assumption. CA35C, CA36C and CA37C are used as landed.
