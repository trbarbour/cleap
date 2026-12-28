# Report: step CA31O (any finite sequence of pages, checked as they arrive)

28 December 2026 · Claude for Timothy Barbour · Brief CA31O in `doc/TASK-AGDA-CA31.md` (#1259) · Trace [`doc/trace/CA31O.md`](../trace/CA31O.md) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` · Sources [`agda/clients/CA31O/`](../../agda/clients/CA31O), [`agda/test/refused/CA31O/`](../../agda/test/refused/CA31O), [`agda/ca31o/`](../../agda/ca31o)

## 1. Answer

**Any finite sequence of pages can be read page by page, and is equal to one long page.** Each page is checked when it arrives, and its rows can be used at once. If all pass, then together they are the page that one request for all those rows gives: the same label, rows, next number and both flags. In the other direction, every way to cut a page into right pages passes. This holds for every equation, fuel and start of CA30O, and for all lengths.

**Rows that were given out stay right if a later page is refused.**

**Checking each page finds what joining first hides.** A page in the middle can deny that rows follow. Joined first and checked once, the long page is right, and nobody notices. But someone who read as far as that page would have stopped too early.

**A page of length 0 can't keep a reader busy.** The reader asks for none, and says that it stands still. With a positive length it takes at most as many pages as there are rows left, whoever answers.

**It is also cheaper when there are many pages.** For 20,000 rows in pages of 10 it takes 16 ms, and CA30O's `join` used again and again takes 226.

## 2. How it works

- **The start.** A sequence begins with a page of length 0 for the start. It is checked like the others. So the empty sequence has a next number and both flags, and they are right.
- **What is kept** is the question that all pages so far answer, the next number and both flags. The rows are given out, and not kept.
- **The next question** has the same equation, bounds and fuel, and starts at the next number. CA29O's `verdict` checks the page against it. So a page for another fuel is refused by its label.
- **As long as there are rows.** `fetch` asks someone for pages of one length. It ends with one of four words: no more rows, more rows but all allowed pages are made, standing still, or a page that is refused.

## 3. What is proved

| Statement | Name in `CA31O.Right` |
| --- | --- |
| Whatever pages came, if all passed, together they are the page of so many rows from the same start | `one-slice` |
| Right pages of any lengths pass, and give that page | `honest-passes` |
| The rows given out before a page is refused are the first rows of the right ones | `right-until` |
| The empty sequence is the page of length 0 that it began with | `no-pages` |
| If a row remains at this fuel, a page of positive length has a greater next number | `moves-on` |
| A page of length 0 has the same next number and flags | `stands-still` |
| Whoever answers, no more pages pass than there are rows left | `few-pages` |
| If it says that no rows are left, all rows from the start were given out, whoever answered | `all-of-them` |
| With right answers, a positive length and as many pages allowed as rows are left, it says so | `comes-to-end` |

"No more rows" is about this fuel. Whether the search has ended is the other flag, as at CA29O. **Not proved:** time and live data.

## 4. Small cases

The equation is x + 2 y = 4 with x up to 4 and y up to 2. It has three answers from fuel 5 on, and the search ends at 6. All that is expected is written by hand in `Controls`.

| Case | What is seen |
| --- | --- |
| Three pages of one row | the page of three (`by-ones`) |
| No pages: at the start, behind the last row, past the end | the next number and both flags (`empty`). If the first page has a wrong flag it is refused (`empty-wrong`) |
| Two rows asked for at the end, and one there | it passes (`short-last`), and an empty page behind it, too (`past-last`) |
| A short page with rows behind it | refused (`short-middle`) |
| Pages of length 0 in the middle | nothing changes (`no-length`) |
| The second page is for fuel 6, and its rows are right | refused as an answer to another question (`other-fuel`) |
| The second page says that nothing follows | refused (`flag-seen`). Joined first it passes (`flag-hidden`) |
| A million pages of length 0 allowed | none is asked for (`standing`) |
| Someone who always gives the first page | refused at the second one (`again`) |

**Checks that must fail,** each with an accepted twin in the same file:

- `HiddenFlag`: the page that denies the rows behind it, offered as one that passes.
- `OtherFuel`: an empty page after the last row, for another fuel. But for its label it is the right one.
- `NoLength`: pages of length 0, offered as if they came to the last row.

## 5. The compiled client

`run.py check` compares the client with a model that tries all pairs within the bounds. No proof is compiled in.

- **Given sequences.** 34,956 sequences of up to six pages with lengths 0 to 3, half of them with a wrong page, for small equations, all fuels around both ends and starts up to two past the last row. All replies are as expected. 26,268 pass, 3,884 of them empty. In the others the reason is right, and so are all rows given out before.
- **Hidden by joining.** Of the sequences that are refused, 157 pass if they are joined first. In 74 a page in the middle has the wrong word on whether rows follow, and in 83 on whether the search has ended.
- **As long as there are rows.** 62,144 requests end as expected, never with more pages than rows were left. With length 0 no page is asked for.

**Rows checked, as GHC counts them,** for 100 rows. Each page costs one more look, to see whether a row follows.

| Pages | Page by page | Joined, then once |
| ---: | ---: | ---: |
| 0 (no rows) | 1 | 1 |
| 1 | 102 | 101 |
| 10 | 111 | 101 |
| 100 | 201 | 101 |

**Time and memory,** for 20,000 rows of one equation. GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 4 ms. The client also makes the pages, which is part of all times. All samples are in [`agda/ca31o/recorded/`](../../agda/ca31o/recorded).

| Rows in a page | How | Median ms (range) | Allocated MB | Most live MB |
| ---: | --- | ---: | ---: | ---: |
| 1 | page by page | 49 (48 to 52) | 109 | 1.5 |
|  | joined, then once | 3,314 (3,248 to 3,387) | 17,602 | 4.7 |
| 10 | page by page | 15.5 (15.3 to 15.9) | 31 | 0.2 |
|  | joined, then once | 226 (222 to 240) | 1,475 | 2.0 |
| 100 | page by page | 12.3 (11.4 to 12.8) | 23 | 0.1 |
|  | joined, then once | 29 (28 to 31) | 134 | 1.8 |
| 1,000 | page by page | 11.8 (11.3 to 12.0) | 22 | 0.2 |
|  | joined, then once | 18.5 (17.8 to 19.0) | 33 | 1.8 |
| 20,000 | page by page | 15.3 (14.8 to 15.5) | 17 | 1.8 |
|  | joined, then once | 15.0 (14.8 to 15.9) | 17 | 1.8 |

Asking with `fetch` takes as long as "page by page" or less. The joined pages are slow because `join` puts each page behind all rows so far and copies them. Joining from the last page to the first would avoid that, but not the hidden flag. "Most live" is from a separate run in which the collector works very often.

## 6. Limits

- One equation in two unknowns, as in CA29O and CA30O.
- All pages are for one fuel. If the fuel grows, rows can come in between, and a new sequence has to begin.
- `fetch` asks for pages of one length. For lengths that change there is `read`, and no theorem on the number of pages.
- Rows are given out before the search is known to have ended. The last flag says whether it has.

## 7. Recommendation

1. Read pages with `read` or `fetch`, and check each. Use CA30O's `join` for two pages that were both checked, and not in place of checking them.
2. No adoption is proposed. Nothing in Saved or in the command changes.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca31o/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base c0e7d49f9158c8249a417565d5e62a1fa2ca18a7`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca31o/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=c0e7d49f9158c8249a417565d5e62a1fa2ca18a7 agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request.
