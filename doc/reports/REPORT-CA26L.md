# Report: step CA26L (a generated query with coins worth 2 and 3)

26 December 2026 · Claude for Timothy Barbour · Brief: CA26L in `doc/TASK-AGDA-CA26.md` (PR 975) · Builds on [CA11H](REPORT-CA11H.md), [CA18B](REPORT-CA18B.md), [CA23N](REPORT-CA23N.md) and [CA24G](REPORT-CA24G.md) · Trace [`doc/trace/CA26L.md`](../trace/CA26L.md) · Base `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b` · Sources [`agda/clients/CA26L/`](../../agda/clients/CA26L), [`agda/test/refused/CA26L/`](../../agda/test/refused/CA26L), [`agda/ca26l/`](../../agda/ca26l)

## 1. Answer

**`2·x + 3·y = t` can be generated and certified with the landed commands. The syntax doesn't block it.** The source language has no product, so a worth is written as repeated use:

```agda
offer t b c = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t ((x + x) + (y + (y + y)))) (pair x y))
```

For every target, both bounds and every fuel:

| Statement | Theorem in `Right` |
| --- | --- |
| The answers are the solutions whose draw price is within the fuel, in order, each once; the search has ended exactly if `b + c` is at most the fuel | `offer-is` |
| A pair is an answer if and only if it is such a solution | `member-to`, `member-from` |
| The values of the generated source term are exactly the bounded solutions | `source-to`, `source-from` |
| With the coin worth 3 first, the same answers come at each fuel, exactly reversed, with the same status | `turned-answers`, `turned-status` |

The three generated queries have CA8's certificate at every fuel (`Query.certified`). They stand on a registry of this step's own, on top of CA11H's. The shared registry is unchanged.

## 2. Findings

**The guard and not the bindings decides the draw order.** A binding draws nothing until its number is asked for. If only the two `bind`s are exchanged, the whole outcome stays the same at every fuel (`bindings-same`). To draw the coin worth 3 first, the guard has to name it first. So a control that only exchanges the bindings would have tested nothing.

**A repeated use costs no fuel.** The first use of a number draws it. After that it is known (`Closed.again`). So a worth of 3 costs the same as a worth of 1, and the price is CA24G's, unchanged.

**The proof about the search is for any two worths above 0** (`Closed.along`). A further offer needs its own generated declaration, and three lines to connect it.

## 3. The tie at 9

With both bounds 3 there are two payments, both at price 4.

| Fuel | 2 first | 3 first | Status |
| --- | --- | --- | --- |
| 3 | none | none | cut |
| 4 | (3, 1), (0, 3) | (0, 3), (3, 1) | cut |
| 6 | (3, 1), (0, 3) | (0, 3), (3, 1) | exhausted |

One unit of fuel brings two answers. At fuel 4 all payments are there, and the status is still `cut`.

## 4. How it is proved

1. **The search.** CA18B reads the guard from the generated term as a list of uses. `Closed.along` follows the search through them. The three generated trees are compared with this reading by `refl`.
2. **The model.** The result is CA13D's two draws with a test of the sum (`Right.small-model`).
3. **The list.** `Model.rows` goes through the first number from its bound down, and tries the one partner that division gives. It has exactly the solutions, in order (`rows-to`, `rows-from`, `rows-ordered`).
4. **The source.** At fuel `b + c` the search is complete, so the certificate gives the values of the source term.

CA25L has a similar model for two worths. It isn't on the base, so nothing of it is used, and the lemmas about the two draws are proved here again.

## 5. Cases

All by `refl` on the generated programs, in `Controls`.

| `t`, `b`, `c` | Payments | Shows |
| --- | --- | --- |
| 12, 6, 4 | (6, 0), (3, 2), (0, 4) at 5, 7, 7 | cut at 4, 5 and 7, and complete at 10 |
| 9, 3, 3 | (3, 1), (0, 3) at 4, 4 | the tie |
| 0, 1, 1 | (0, 0) | nothing owed |
| 1, 1, 1 | none | no solution at all |
| 12, 5, 3 | (3, 2) | each bound takes one away |
| 12, 2, 3 | none | the bounds take all of them |

| Faulty rule | Refuted by | Passes for |
| --- | --- | --- |
| One unit of fuel brings one answer at most | `one-at-a-time` | |
| The draw order doesn't show | `order-shows`; refused `DrawOrder` | a single payment, `one-payment` |
| All payments are there, so the search has ended | `complete-is-ended` | fuel 6 |
| The second coin is worth 2 | refused `OwnWorth` | 10 as 2 and 2 |

## 6. Limits

- Two numbers and these two worths. A worth is a size of the source text, so a large one makes a long guard.
- `rows` makes one test for each number up to the bound. It is a specification, not the fast list, which is CA25L's.
- That the affordable answers are the front of the list isn't stated here. It is CA25L's theorem for worths `a < d`, and applies once both steps are in `main`.
- Nothing was compiled or timed. The brief asks for none.

## 7. Recommendation

**Connect CA25L's list and CA25M's updates to this query once all three have landed.** It is the first generated query with both worths above 1. No decision of Tim's is needed for this step to land.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(grep '^clients' agda/ca26l/roots.txt)`: all five core modules pass.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit. Its eight parts run in CI. Here only the audit, the five modules and the two refused files were run.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. No holes, postulates or unresolved assumptions.
