# Report: step CA24H (the case of equal coefficients)

26 December 2026 · Claude for Timothy Barbour · Brief: CA24H in `doc/TASK-AGDA-CA24.md` (PR 866) · Builds on [CA23N](REPORT-CA23N.md) · Trace [`doc/trace/CA24H.md`](../trace/CA24H.md) · Base `01be3ec847ba15075c2f918e327ed5881e20bc81` · Sources [`agda/clients/CA24H/`](../../agda/clients/CA24H), [`agda/test/refused/CA24H/`](../../agda/test/refused/CA24H), [`agda/ca24h/`](../../agda/ca24h)

## 1. Answer

**For `x + y = t` a part of the answers can be there at one fuel only.** With `x` up to `b`, `y` up to `c` and `t > 0`:

| Fuel `m` | Answers | Theorem in `Right` |
| --- | --- | --- |
| less than `b + c + 1 - t` | none | `below-it` |
| **exactly `b + c + 1 - t`** | **the pairs with a 0:** `(t , 0)` if `t ≤ b`, then `(0 , t)` if `t ≤ c` | `at-one-fuel` |
| more | all of them | `above-it` |

For `t = 0` the one pair needs `b + c`.

**The middle row is a proper part only if there is a pair with a 0 and one without:** if `t ≥ 2`, both bounds are at least 1, and `t ≤ b` or `t ≤ c`. Otherwise no fuel gives a part. With `t = 1` or a bound of 0 every answer has a 0, so all of them are there at this fuel. With `t` above both bounds none has a 0, so none is there yet. This condition is an argument, compared with the 1,350 small queries of section 6, and not a theorem in Agda.

**So "the two endpoints" are what a cut leaves at one single fuel, and only if both bounds reach the target.** At any other fuel the first and the last answer are the ends of the whole list, and they needn't have a 0.

**The arithmetic equals CA23N's generated search,** in order, multiplicity and status, for every target, both bounds and every fuel (`Right.direct-right`). All 61 answers for 60 take 0.004 ms, against 59 ms for the search. A reader gives the first and the last answer without those between them, at every fuel (`Right.outer-right`), in 0.002 ms, also if a million lie between.

## 2. Why

A pair costs `b - x` for the first draw and `c - y` for the second, and one more for each number that isn't 0. Along the line `x + y` stays the same, so the price is

> `b + c - t`, and 1 for each number that isn't 0.

It is the same for all pairs inside, and one less for a pair with a 0. The place on the line doesn't matter otherwise.

**The whole list** begins at `x = min(t, b)` and goes down as long as `y` is within `c`. `Even.pairs` computes its length first and then makes one pair for each step.

**The list and the status are proved apart.** `answers-right` says nothing of the status. That is CA20M's rule, `b + c ≤ m`, and asks for no pair. **The list can be whole long before the search has ended:** for `t > 2` it is whole from `b + c + 2 - t` on, and up to `b + c - 1` the status says cut. A client may not read "cut" as "something is missing", nor a whole list as "exhausted" (`Controls.whole-is-end`).

## 3. What is proved

| Statement | Where |
| --- | --- |
| The answers are none, the pairs with a 0, or the whole line | `Right.answers-right` |
| The status is the rule | `Right.status-right`, from CA23N |
| The whole outcome is the generated search's | `Right.direct-right` |
| The three rows of the table above | `Right.below-it`, `at-one-fuel`, `above-it` |
| The reader's pairs are the first and the last answer of the search, once if they are one | `Right.outer-right` |
| For the first answer, all, and the first and last: the reply with its status is the reference's | `Joined.reply-right` |

## 4. Cases

All by `refl` in `Controls`.

| Query: `t`, `b`, `c` | Fuel | Answers |
| --- | ---: | --- |
| 3, 4, 4 | 5 | none, cut |
| | 6 | `(3 , 0)`, `(0 , 3)`, cut |
| | 7 | all four, cut |
| | 8 | all four, exhausted |
| 0, 2, 3 | 4; 5 | none, cut; `(0 , 0)`, exhausted |
| 5, 2, 3: one pair | 1; 2 | none, cut; `(2 , 3)`, cut |
| 6, 2, 3: too high | 9 | none, exhausted |
| 3, 1, 4: unequal bounds | 3; 4 | `(0 , 3)`; `(1 , 2)`, `(0 , 3)`; both cut |
| 3, 4, 1: the same, exchanged | 4 | `(3 , 0)`, `(2 , 1)`, the last list exchanged and reversed |
| 5, 3, 3: odd | 6 | `(3 , 2)`, `(2 , 3)`: no pair is its own partner |
| 4, 3, 3: even | 6 | `(3 , 1)`, `(2 , 2)`, `(1 , 3)` |

| Faulty rule | Refuted by | Passes for |
| --- | --- | --- |
| The pairs with a 0 are always the first and last | `zeros-wrong`: 4, 3, 3 has `(3 , 1)` and `(1 , 3)` | the partial fuel |
| Nothing between none and all | `no-middle-wrong` | the fuels beside it |
| A whole list means that the search has ended | `whole-is-end`; refused file `WholeButCut` | fuel `b + c` |

## 5. Work and time

**Entered,** counted by GHC. For the arithmetic: pairs of the line. For the others: nodes of the tree.

| `t`, `b`, `c`; fuel | Asked | **Arithmetic** | Search, one after the other | Reference |
| --- | --- | ---: | ---: | ---: |
| 60, 60, 60; 120: 61 answers | first | **1** | 183 | 11,221 |
| | all | **61** | 11,221 | 11,221 |
| | first and last | **0** | 11,221 | 11,221 |
| 60, 60, 60; 61: the two ends | first | **0** | 183 | 3,905 |
| | all | **0** | 3,905 | 3,905 |
| 120, 60, 60; 120: one answer | first | **1** | 5 | 7,443 |
| 121, 60, 60; 120: none | first | **0** | 7,441 | 7,441 |
| 50, 60, 30; 90: 31 answers | first | **1** | 723 | 5,082 |
| 50, 30, 60; 90: exchanged | first | **1** | 125 | 5,082 |
| 1,000,000, twice 2,000,000: 1,000,001 answers | first and last | **0** | | |

**Times** in ms with the status, collections included. Median of seven rounds, and the range.

| `t`, `b`, `c`; fuel | Asked | **Arithmetic** | Search, one after the other | Reference |
| --- | --- | ---: | ---: | ---: |
| 60, 60, 60; 120 | first | **0.0017** (0.0014-0.0021) | 0.98 (0.89-1.23) | 59.8 (56.9-78.7) |
| | all | **0.0041** (0.0037-0.0056) | 59.0 (56.9-72.2) | 59.3 (53.6-62.1) |
| | first and last | **0.0018** (0.0017-0.0022) | 58.9 (56.0-60.8) | 60.4 (58.6-72.8) |
| 60, 60, 60; 61 | first | **0.0015** (0.0014-0.0021) | 0.95 (0.89-1.20) | 12.7 (12.5-13.0) |
| | all | **0.0017** (0.0014-0.0021) | 12.6 (12.2-21.8) | 12.8 (12.5-16.5) |
| 120, 60, 60; 120 | first | **0.0019** (0.0016-0.0023) | 0.059 (0.041-0.092) | 43.4 (42.6-44.2) |
| 121, 60, 60; 120 | first | **0.0017** (0.0016-0.0029) | 42.4 (42.0-46.4) | 42.8 (41.3-44.7) |
| 1,000,000, twice 2,000,000; 4,000,000 | first | **0.0025** (0.0023-0.0035) | | |
| | all | **69.9** (69.0-104.9) | | |
| | first and last | **0.0023** (0.0022-0.0028) | | |

- **A lazy search gives the first answer early, but the last one only at the end.** So first and last together cost it the whole tree.
- **Most of the 0.002 ms is reading the request and printing the reply.** The query without an answer costs as much.
- Allocation for all 61 answers: 0.018 MB, against 12 MB for both searches.
- **Live data** are 0.05 MB for the arithmetic, 0.09 for the lazy search and 0.2 to 0.4 for the reference. Only all 1,000,001 answers need more, 23 MB. Why that list is not dropped while it is counted was not looked into.

## 6. How it was measured

- **Correctness first.** 25,085 compiled requests agree with a model in Python that draws number by number and knows no rule: 1,350 small queries with every fuel up to one more than enough, and 43 larger ones, each for three engines and three demands. For the query with 1,000,001 answers the expected list is written down directly.
- **The rule itself was looked for in the model's lists.** Of the small queries 34 have a part of their answers. These are the ones at the fuel `b + c + 1 - t` that meet the condition of section 1. 136 have all answers while the search is cut.
- **Counts** come from a program of its own, built with `-O0 -fhpc`, one process for each request ([`recorded.txt`](../../agda/ca24h/recorded.txt)). No engine enters another one's functions.
- **Times** come from GHC's runtime, with Agda's usual flags and `-rtsopts`: 39 requests, in the opposite order in every second round, each in a fresh process, after a warm-up round. Quick requests are repeated within one process, up to 3,000 times, and the start of the process isn't counted. Every output is compared. The limits were 60 s and 4 GB of heap, and none was reached. One check of another branch was in memory and stopped meanwhile. Nothing else ran.
- **Live data** are the most that a full collection found, one after each 256 kB of allocation, apart from the times ([`memory.txt`](../../agda/ca24h/memory.txt)).
- Intel Xeon at 2.1 GHz with four processors. All samples are in [`raw.csv`](../../agda/ca24h/raw.csv), the full tables in [`table.txt`](../../agda/ca24h/table.txt).

## 7. Recommendation

**Use the arithmetic for this query, and don't build a client on "the two endpoints under little fuel".** That case is one fuel wide. If a client wants two extreme answers, the reader gives them at every fuel.

It is hand-made for this guard. No decision of Tim's is needed for this step to land.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca24h/run.py check'` compares and counts, in about four minutes. CI doesn't run it.
- The same with `measure 7 <file>` and `memory`; `python3 agda/ca24h/run.py table agda/ca24h/raw.csv` prints the table from the samples.
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca24h/roots.txt)`.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
