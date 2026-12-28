# Report: step CA32O (pages whose lengths come from a finite list)

28 December 2026 · Claude for Timothy Barbour · Brief CA32O in `doc/TASK-AGDA-CA32.md` (#1315) · Trace [`doc/trace/CA32O.md`](../trace/CA32O.md) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` · Sources [`agda/clients/CA32O/`](../../agda/clients/CA32O), [`agda/test/refused/CA32O/`](../../agda/test/refused/CA32O), [`agda/ca32o/`](../../agda/ca32o)

## 1. Answer

**There is a reader for any finite list of page lengths, and it always ends.** Each length is a grant: so many rows may come in the next page. CA31O's reader had one length for all pages.

**With positive grants and right answers, only the sum counts.** The reader comes to the last row if and only if the grants in all are as many as the rows that are left. If they are fewer, it gives out exactly that many rows. CA31O asked for as many pages as there are rows, which is far more than needed for long pages.

**Whoever answers, no more pages pass than there are rows left,** and each one that passes gets further.

**A grant of 0 stops the reader.** Nobody is asked, and nothing changes. The reader says which grants are behind it.

**A refused page costs nothing that came before.** The rows from before it are right, and the reader says where it was and which grants it hasn't used. So it can go on from there with someone else's pages.

**A page for another fuel is refused, even if the rows are the same.** A new fuel needs a new sequence, which begins with a checked page of length 0.

## 2. How it works

`along` goes through the list and keeps what CA31O keeps: the question that all pages so far answer, the next number and both flags. In each step it looks at three things, in this order.

1. Is a further row there? If not, it ends with `no-more-rows`.
2. Is there a grant? With none left it ends with `used-up`, and at a 0 with `no-grant`.
3. Is the page right? CA29O's `verdict` checks it against the next question. If not, it ends with `wrong` and the reason.

All ends have what was reached and the grants that weren't used. `positives` takes the zeros out of a list, for those who want to pass over them.

## 3. What is proved

For every equation, fuel, start and finite list.

| Statement | Name in `CA32O.Right` |
| --- | --- |
| Whoever answers, and however it ends: the list is the used grants and then the unused ones. Each used one is positive and gave a page that passed. The rows that were given out, the next number and both flags are those of one page of that length in all. And the reason for the end is right | `accounts` |
| At most as many pages pass as there were rows left | `few-pages-along` |
| The next number grows by at least the number of pages | `goes-far` |
| With right answers and positive grants, as many in all as rows are left, all rows are given out | `has-all` |
| If they are fewer, just that many rows are given out, and all grants are used | `too-little` |
| At a grant of 0 nobody is asked | `nobody-asked` |
| Without the zeros the grants have the same sum | `without-zeros` |
| With equal positive grants it is CA31O's `fetch` | `one-length` |
| A page for another fuel is refused, whatever its rows are | `other-fuel` |
| A new sequence begins right, whoever answers | `from-the-start` |

In `accounts` the end `no-more-rows` means that all rows from the start on were given out. "No more" is about this fuel. Whether the search has ended is the other flag. **Not proved:** time and live data.

## 4. Small cases

The equation is x + 2 y = 4 with x up to 4 and y up to 2. It has three answers from fuel 5 on, and the search ends at 6. All that is expected is written by hand in `Controls`.

| Case | What is seen |
| --- | --- |
| Grants 1, 2 and 7 | one row, two rows, and 7 is left (`one-then-two`) |
| Grants 2 and 7 | the last page is short (`short-last`) |
| Grants 1, 1 and 1, and grants 1 and 1 | all rows, and one too few (`just-enough`, `one-less`) |
| Nothing but zeros | nobody is asked (`all-zero`). With no row left it says that instead |
| Grants 1, 0 and 2 | it stops after one row. Without the 0 all rows come (`zero-between`), and it can go on (`goes-on`) |
| The second page says that nothing follows | refused. The first row stays, and with right pages the others follow (`false-middle`, `from-another`) |
| A short page with rows behind it | refused (`short-middle`) |
| Fuel 5 and fuel 6 | the same rows (`same-rows`). A change within the sequence is refused (`other-within`), and a new one gives the rows that are left (`other-anew`) |
| Fuel 3 and fuel 5 | with 3 one row is all there is. With 5 a new sequence from there gives the other two (`more-with-more`) |

**Checks that must fail,** each with an accepted twin in the same file: `ZeroGrant`, a list with a 0 in it that comes to the end. `FalseMiddle`, the page that denies the rows behind it. `OneLess`, grants for two rows where there are three.

## 5. The compiled client

`run.py check` compares the client with a model that tries all pairs within the bounds. No proof is compiled in.

- **Lists of up to six grants.** 210,104 requests for 3,702 questions print what is expected. For each list one page is also changed. With right pages the reader comes to the last row just when the grants before the first 0 are enough. In 2,888 cases they are exactly as many as the rows, and in 429 one less.
- **Refusals.** All seven reasons occur, 2,940 times in all. The rows before were right each time, 844 times there were some, and right pages for the grants that were left gave the rows after them.
- **One more fuel.** In 7,330 cases the rows are the same. A page for that fuel in the old sequence is refused each time.
- **Equal grants.** 7,404 requests agree with `fetch`.

**Pages and rows, as GHC counts them.** Only pages that are used are asked for. One more look is needed for each page, and one for the page of length 0 at the start.

| Grants | Pages asked for | Rows given out | Rows checked |
| --- | ---: | ---: | ---: |
| none | 0 | 0 | 1 |
| one of 100 | 1 | 100 | 102 |
| 1 and 99 | 2 | 100 | 103 |
| 1, 2, 3 and 4, ten times | 40 | 100 | 141 |
| 100 of 1 | 100 | 100 | 201 |
| 100 of 0 | 0 | 0 | 1 |
| 50, 0 and 50 | 1 | 50 | 52 |
| 300, 400 and 100 of 1, with 199 rows left | 1 | 199 | 201 |

**Time and memory,** for 20,000 rows of one equation. GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 5 ms (4 to 5). No run was stopped by a limit. The client also makes the pages, which is part of all times. All samples are in [`agda/ca32o/recorded/`](../../agda/ca32o/recorded).

| Grants | Reader | Median ms (range) | Allocated MB | Most live MB |
| --- | --- | ---: | ---: | ---: |
| 20,000 of 1 | here | 56.5 (52.7 to 65.3) | 77 | 1.2 |
|  | CA31O's `fetch` | 49.2 (44.5 to 62.9) | 69 | 1.2 |
|  | CA31O's `read` | 68.3 (63.6 to 77.1) | 109 | 1.5 |
| 2,000 of 10 | here | 19.0 (17.6 to 19.9) | 23 | 0.2 |
|  | CA31O's `fetch` | 19.2 (18.4 to 21.6) | 22 | 0.1 |
|  | CA31O's `read` | 21.3 (19.1 to 22.9) | 31 | 0.2 |
| the same, with a 0 before each that is taken out | here | 20.0 (19.6 to 24.7) | 24 | 0.3 |
| 1 and 19 in turn | here | 18.1 (18.0 to 19.8) | 23 | 0.2 |
|  | CA31O's `read` | 22.2 (18.8 to 23.3) | 31 | 0.2 |
| 1, 2, 3 and so on to 199, and 100 | here | 15.2 (14.3 to 31.4) | 17 | 0.1 |
|  | CA31O's `read` | 16.5 (15.6 to 17.9) | 23 | 0.1 |
| one of 20,000 | here | 22.8 (21.1 to 24.5) | 17 | 1.8 |
|  | CA31O's `fetch` | 22.4 (21.2 to 23.0) | 17 | 1.8 |

So the list costs almost nothing beside `fetch`: 8 MB more for 20,000 grants, which also have to be read from the input. `read` is a little slower, as its pages are given in a list. "Most live" is from a separate run in which the collector works very often.

## 6. Limits

- One equation in two unknowns, as in CA29O to CA31O.
- The list has to be known before the first page. Grants that depend on what was read need a new list, which can begin where the old one ended.
- Rows are given out before the search is known to have ended.

## 7. Recommendation

1. Use `along` where the lengths of pages change. For one length `fetch` is as good.
2. Give grants that are as many as the rows in all, and not a number of pages.
3. Nothing in Saved or in the command changes, and no adoption is proposed.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca32o/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base be9e3a710e05983cd126d2d6187236abf04083e6`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca32o/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=be9e3a710e05983cd126d2d6187236abf04083e6 agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request. It was not run here.
