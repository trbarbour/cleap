# Report: step CA33B (the guide's search after any first decisions)

29 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA33.md` (PR 1378), CA33B · Trace [`doc/trace/CA33B.md`](../trace/CA33B.md) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` · Sources [`agda/clients/CA33B/`](../../agda/clients/CA33B), [`agda/test/refused/CA33B/`](../../agda/test/refused/CA33B), [`agda/ca33b/`](../../agda/ca33b)

## 1. Answer

**CA32A's theorem no longer needs open draws.** For any list of decisions δ, all t, b and c, and every fuel, the guide's search returns this list, in this order: the pairs (x, y) with x + 4y = t whose numbers δ still permits, and whose open questions fit into the fuel (`after-any`, `certified-any`).

**It ends exactly if the fuel is at least the most open questions on a path through both draws** (`finished`, `needed`). Decisions never add questions, so this is at most b + c (`most-below`).

The same holds for a charge q that arrives at run time, with y ×ⁿ q in place of the fixed charge (`charged-any`), through CA32B's dispatch.

## 2. What δ leaves of a draw

A draw `upTo m` asks "is it m?", then "is it m - 1?", and so on. `rest δ s m` computes what is left of it at the place s:

| δ says about the next question | What is left |
| --- | --- |
| yes | that number alone, without a question. Nobody asks about smaller ones |
| no | the rest of the draw, without this question |
| nothing | the number after one question, and the rest after one question |

`paths` lists the numbers left, each with its open questions, and `most` is the largest count. The largest count is the last number's (`most-is-there`). The numbers strictly fall and don't exceed m (`rest-falls`, `rest-below`), so none is there twice.

`rest` uses the runtime's own lookup, `decided`, which takes **the first entry of δ for a key**. No premise says that δ is consistent, has each key once, or came from a search.

## 3. What follows

- **Which pairs are returned:** `returned` and `returns` say it for one pair, as conditions on x and y.
- **Open draws are a special case:** the rests are then the whole draws (`open-rests`), and the list and status are CA32A's (`open-again`).
- **Only the rests matter:** two lists of decisions that leave the same of both draws give equal results for every fuel (`same-rests`).
- **Not only the guide's price:** `searched` holds for any price that CA32B's `Price` can write.

## 4. Closed cases

A run of 4, at most 4 short pieces and 2 long ones of 4. The pairs are (4, 0) and (0, 1). The expected lists in `Controls` are written by hand.

| Decided first | Fuel | Result |
| --- | --- | --- |
| nothing | 6 | both, ended |
| nothing | 5 | (4, 0), cut |
| x isn't 4 | 5 | (0, 1), ended. A valid pair is gone |
| x is 3 | 3 | (4, 0), ended. The questions 2 and 1 are unreachable |
| the same, and "not 2" and "is 1" | 3 | the same. Decisions about unreachable questions change nothing |
| x is 4, then x isn't 4 | 6 | (4, 0), ended. The first entry counts |
| x isn't 4, then x is 4 | 6 | (0, 1), ended |
| x is neither 4 nor 3 | 0 | nothing, cut |
| x is 4 | 0 | nothing, cut. The questions of y are open |
| x is 4, y is neither 2 nor 1 | 0 | (4, 0), ended. No question is open |
| x isn't 3, x is 1 | 4 | (4, 0), ended. Questions 4 and 2 stay open |

**A cut doesn't mean that a pair is missing.** The status follows the longest open path, also if that path has no pair. With "x isn't 3, x is 1" fuel 3 has the only pair, and the search is still cut.

**Three refused files,** each with an accepted twin: `LastCounts` (the last of two decisions counts), `RemovedPair` (the removed pair is returned) and `OneShort` (one question too few still ends).

## 5. Limits

- The keys are those of the search tree at the guide's supply. A preset written for the source, such as "not four short pieces", has to be translated into such a key first. That is CA33Q.
- The theorem is about the draws of this problem's shape: two draws up to a bound, a sum and an equation.
- No program was compiled and nothing was timed.

## 6. Reproducing this

- The audit: `agda/caf2/run.sh roots $(cat agda/ca33b/roots.txt)`. Inventory: `agda/caf3/inventory/CA33B.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=5a3df3da925f27308e7ec899c02aec2e32423e3e agda/scripts/check.sh`. CI runs all of it.
- No unresolved assumption. CA31A, CA32A and CA32B are used as landed.
