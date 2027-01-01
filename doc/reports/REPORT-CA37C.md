# Report: step CA37C (two answers by depth on the chain)

31 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA37.md` (PR 1637), CA37C · Trace [`doc/trace/CA37C.md`](../trace/CA37C.md) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` · Sources [`agda/clients/CA37C/`](../../agda/clients/CA37C), [`agda/test/refused/CA37C/`](../../agda/test/refused/CA37C), [`agda/ca37c/`](../../agda/ca37c)

## 1. Answer

**A second answer to the same draw never helps. A second answer to an earlier draw can.** The chain is CA35C's: x up to b, y up to x, z up to y. The request is "this draw isn't v", after any old answers.

- **One draw** (`one-is-enough`): suppose some new answers to a draw, however many, together take v out in every branch that is left. Then one answer does it too. So CA36C's `decide` already finds everything of that kind.
- **Several draws:** with x at most 1, "y isn't 0" needs two answers. In the branch x = 0 there is nothing but 0, and no answer to y empties a draw. "x is 1" takes that branch away, and "y is all of x" does the rest.
- **`decide` now covers at most two new answers to any draws at any depths.** It finds a list that leaves exactly the wanted rows, or proves that no such list does.

CA36C's successes come first and keep their outcome at every fuel (`as-before`). Nothing is installed.

## 2. Two meanings of the request

- **By draws,** as in CA36C: in every branch the draw loses v and nothing else. A branch with nothing but v refuses the request.
- **By rows,** new here: the rows (x, y, z) are those without v, in their order (`Does`). A branch with nothing but v may disappear.

A success by draws is one by rows (`one-before`). The search with the new answers has the wanted rows: all if it ended, some in order if it was cut, at every supply and fuel (`ask-right`).

For a success by rows only, there is no claim that a cut search stops where a filtered one would. The branch is gone, so its draws use no fuel.

## 3. Why one is enough for one draw

Take a branch that offers v. What is left of its draw settles which answer is needed:

- **Something is left below v:** a "no" at v's depth.
- **v was the last number:** a "yes" at the depth of the number before it.

The same answer works in every other branch where the many answers work (`single`). The proof goes down the depths, and holds for any answers by depth, also ones that replace old answers. If no branch offers v, an answer that nobody asks for will do.

## 4. The finite class

- **Depths:** no draw goes up to more than b, so an answer at the depth b or below is never asked for. `tidy` drops it, and the rows stay (`tidy-rows`).
- **Lists:** nothing, 6b single answers, and their (6b)² pairs. For b = 2 that is 157 lists. The proof carries the refusal over to all lists of at most two answers (`Not-by-two`).
- **Opposite answers to one question:** the first one counts, as in the runtime, in either order (`first-counts`). Such a pair is one answer.

## 5. How often

CA36C's requests: x up to 2, 73 lists of at most two old answers about x and y, v from 0 to 3.

| Draw | One, as in CA36C | One, to another draw | Two | More than two, or nothing |
| --- | --- | --- | --- | --- |
| x | 273 | 0 | 0 | 19 |
| y | 186 | 39 | 22 | 45 |
| z | 147 | 0 | 12 | 133 |

Agda computes the table (`Count`), and a separate Python model gives the same numbers. The model adds two things that aren't proved:

- **Three or more answers** would say 16 of the 133 for z, and none of the others. All other refusals hold for lists of any length.
- **The theorem on one draw** agrees with all old answers, all sets of branches and all v for bounds up to 4: 14,382 requests, with any new answers.

**Examples,** x up to 2:

| Old answers | Request | New answers |
| --- | --- | --- |
| x isn't 2 | y isn't 0 | y is all of x, x is 1 |
| y is all of x | y isn't 1 | x isn't 1 |
| none | y isn't 1 | not with two (depths 1 and 0, and both branches keep rows) |

In the first row, target 2 now gets (1, 1) and target 1 gets no rows. CA36C had no outcome for either.

**Repeated rows:** a user sees (x, y) for a target x + y + z, so z is known and no row comes twice. The model checks it for these requests. A case with repetitions isn't possible with this program.

## 6. Limits

- One exclusion at a time, and at most two new answers.
- **`decide` compares whole lists of rows** for each candidate. That is fine for closed cases with x up to 2. It wasn't compiled or timed, and the number of pairs grows with b² times the rows.
- The order in which the test asks is written by hand for this program, as in CA35C.
- **Three refused files,** each with an accepted twin: `OneOfTwo`, `LastCounts` and `NoOutcome`.

## 7. Reproducing this

- **File roles:** `Depths` and `OneDraw` prove the theorem on one draw. `Rows` and `Decide` hold the decision and what a search has of it. `Controls` and `Count` are computed cases, and no module of the core imports them. The refused files use `Controls`. `Count` takes about 50 seconds with its imports.
- **The audit:** `agda/caf2/run.sh roots $(cat agda/ca37c/roots.txt)`. Inventory: `agda/caf3/inventory/CA37C.tsv`. A copy of `Count` with 23 for 22 is refused, so that check runs.
- **The model:** `python3 agda/ca37c/model.py`, by hand. Its output is in `agda/ca37c/recorded.txt`. CI doesn't run it.
- **The study's whole check:** `CLEAP_AGDA_BASE=d9903a84b871aaf2d4d1d959928b16f54725d6b1 agda/scripts/check.sh`. CI runs all of it.
- No unresolved assumption. CA35C and CA36C are used as landed.
