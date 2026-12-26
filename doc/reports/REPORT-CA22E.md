# Report: step CA22E (only the first answers of a shared plan)

26 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CA22.md`](../TASK-AGDA-CA22.md), CA22E · Trace [`doc/trace/CA22E.md`](../trace/CA22E.md) · Base `cf83846` · Sources [`agda/clients/CA22E/`](../../agda/clients/CA22E), [`agda/test/refused/CA22E/`](../../agda/test/refused/CA22E), [`agda/ca22e/`](../../agda/ca22e)

## 1. Answer

**CA20B's walk can stop as soon as it has k answers.** What it returns is a page: the answers, and the reason why there are no more. The answers are exactly the first k of the runtime's search, with their order and repetitions, for every plan, fuel, quota and earlier decision.

**A full page says nothing about the rest.** Two plans give the same full page, though one search is exhausted there and the other is cut (`one-page`). Only a page that ends before its quota tells the status of the whole search.

**The work of early stopping is that of the part gone through.** One answer from a full tree of 256 blocks takes 8 looks at a split and one block. CA20B's finished result takes 255 looks and 256 prices for the same answer. With 2^60 blocks the page still comes at once.

**A block is taken whole.** In the proved account the solver makes all rows of a block even if one is read, and the count says so. The compiled program does less, since GHC makes rows on demand. That is an observation about the compiled code and not part of the theorem.

## 2. The contract

`paged s k f δ p` is the page of the plan `p` with quota `k`, fuel `f` and earlier decisions `δ`. `s` is any solver with the right rows (`Listed`). `Stop` is `filled`, or `ended j t` with `j` answers of the quota unused and the status `t`.

| Statement | Name |
| --- | --- |
| The page is that of the finished outcome: `paged s k f δ p ≡ page-of k (search f δ (tree p))` | `paged-search`, `paged-shared` |
| Its answers are `few k (answers (search f δ (tree p)))` | `front-is` |
| It ended with status `t`: these are all answers of the search, and `t` is its status | `ended-says` |
| It ended and was exhausted: its answers and the derivations correspond one to one | `complete` |
| It is filled: there are exactly `k` answers | `filled-says` |
| Every answer of any page has a derivation | `sound-page` |

**`filled` has priority.** If the k-th answer is also the last one, the page is filled, and nobody looked further. CA13A's `take` on the stream says the same, and the compiled comparison includes it.

**Completeness has its own premise.** `complete` asks for `ended j exhausted`. It can't be applied to a filled page or to one that was cut.

## 3. Work

`Work.charged` returns the page with a count of looks at a split, prices, solver calls, rows made and rows read.

| Statement | Name |
| --- | --- |
| Counting changes nothing | `charged-is` |
| The rows read are the answers on the page | `read-is` |
| Looks, prices and solver calls are never more than those of CA20B's full walk | `never-more` |
| If the left side fills the page, the right side costs nothing, whatever it is | `sibling-free` |

**Counted in the compiled program** with GHC's coverage counters. "Whole" is CA20B's finished outcome, of which a page is cut out.

| Plan | Quota | Engine | Looks | Prices | Solver calls | Rows made, by the proved account |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| 256 blocks, 512 answers | 1 | page | 8 | 1 | 1 | 2 |
| | 1 | whole | 255 | 256 | 1 | 512 |
| | 9 | page | 11 | 5 | 5 | 10 |
| | 512 | page | 255 | 256 | 256 | 512 |
| one answer, 256 failing blocks | 1 | page | 1 | 1 | 1 | 1 |
| | 2 | page | 256 | 257 | 257 | 1 |
| one block of 1,024 rows | 1 | page | 0 | 1 | 1 | 1,024 |
| 2^60 blocks | 9 | page | 63 | 5 | 5 | 10 |

- **A failing right side is dear.** Asking for a second answer that doesn't exist goes through all 256 failing blocks. No quota avoids that.
- **Compiled solver calls may be fewer than the proved ones.** The finished outcome needed one solver call for one answer, because GHC solves a block when a row of it is asked for. Its looks and prices are all needed, since the runtime's `join` finishes the status first.
- **Compiled rows too.** For one answer of the wide block the program turned one row of 1,024 into bits. For 2^60 rows three answers came at once.
- **Looks, prices and solver calls** of the page agree with the proved account in every counted case. All counts are in `recorded/counts.txt`.

## 4. Controls

**Closed cases by `refl`** in `Controls`: quota zero, an answer followed by a cut, a cut before an answer, a fully failing right side, a sibling with 2^200 blocks, repeated answers, and a block of 64 rows of which one is read.

**The false inference is refuted four times.** A filled page doesn't show that the search was exhausted (`filled-not-exhausted`), nor that it was cut (`filled-not-cut`), nor that these are all answers (`filled-not-all`), nor that there are more (`filled-not-more`).

**Three wrong walks are refuted:** the right side gets the whole quota (`quota-again`), a cut on the left is dropped (`cut-dropped`), and a full page is called the end (`full-as-end`).

**Three wrong programs are all noticed.** The first two of these walks print wrong pages. The third program hides the finished outcome behind the name of a page. Its answers are right, and only the counts show it.

My first set of requests did not notice the dropped cut, because it had no plan whose answer comes after a cut. I added one (`answer-last`).

**Six refused files**, each with an accepted twin: `FilledIsAll`, `CompleteWhenFilled`, `HiddenCut`, `QuotaAgain`, `FreeBlock`, `OtherOrder`.

**The compiled program** agreed with an account in Python on 15,131 requests, 18 of them with results written by hand. It covers both solvers, the search, CA13A's stream and the counts of `Work`.

## 5. Limits

- **No timing.** The step counts work.
- **The plans are written by hand,** as in CA20B. No generated program has been turned into a plan.
- **No next page.** To get more answers one asks again with a greater quota, and the work is done again.
- **The rows of a block aren't delayed** in the proved account. A solver that hands out one row at a time would need its own contract.
- **Compiled counts** hold for Agda 2.8.0.2 of the study's pin and its GHC, on the plans above.

## 6. Recommendation

1. **Offer the page with its reason, never a bare list.** A bare list invites the inference that section 4 refutes.
2. **Ask for one answer more than is shown,** if a client has to know whether there are more. It can cost the whole rest of the search.

## 7. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca22e/run.py'` takes about three minutes, and so does `fault`.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca22e/roots.txt)`. Inventory: `agda/caf3/inventory/CA22E.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=cf83846ae29528ce7e2e739ab03a8aba67974fe8 agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, and the driver's one postulate for input and output.
