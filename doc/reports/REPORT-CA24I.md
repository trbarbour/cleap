# Report: step CA24I (pages, and the status when it is asked for)

26 December 2026 · Claude for Timothy Barbour · Brief [CA24I](../TASK-AGDA-CA24.md#ca24i) · Builds on [CA23G](REPORT-CA23G.md), [CA19B](REPORT-CA19B.md) · Trace [`doc/trace/CA24I.md`](../trace/CA24I.md) · Base `01be3ec8` · Sources [`agda/clients/CA24I/`](../../agda/clients/CA24I), [`agda/test/refused/CA24I/`](../../agda/test/refused/CA24I), [`agda/ca24i/`](../../agda/ca24i)

## 1. Answer

**One session serves pages and the status in any order, and prices each block at most once.** For every plan, fuel, earlier decisions and finite schedule its replies are those of CA19B's outcome, and so of the search. That is proved.

**The first answer doesn't wait for the status.** Of 60 blocks with one row each it needs the price of one, and takes 3 ms instead of 12 with CA19B's solver. The first question for the status pays for the rest. After that the question is free.

**Keeping CA19B's outcome is as good once the status is wanted.** Compiled, that outcome is made on demand and once. The session is ahead in two cases: the status is never asked for, or a block isn't paid. Then it stops pricing there, and takes 4 ms instead of 12.

**CA23G's reader alone isn't enough for such a user.** It goes through each page twice, and prices all blocks for each status. Ten pages with a status after each take 58 ms with it, and 12.5 with the session.

It is a study in the verified core. Nothing landed is changed, and nothing is adopted.

## 2. The session

It holds four things: the row that was shown last, the status of the blocks that have a price so far, those of them that are paid and not read yet, and the blocks without a price.

- **A page** goes on from the last row, then through the paid blocks, then through the others. It gives its answers and the next session in one run.
- **The status** prices on, up to the first block that isn't paid. It asks no solver and makes no row. The paid blocks are kept with their decisions for the later pages.

## 3. What is proved

| Statement | Name in `Right` |
| --- | --- |
| **Any finite schedule gets the replies of CA19B's outcome** | `served-store` |
| **The same for the search** | `served-search` |
| A page, and what is left after it | `page-right` |
| The status is that of the whole search, whenever it is asked for | `status-right` |
| Asking again changes nothing in the session, which has then nothing left to price for it | `asked-once` |
| The first page and the status are CA23G's | `first-page`, `same-status` |

Two sessions that are right and do too much are proved to give the same replies: CA23G's reader with nothing added (`Controls.twice-right`), and CA19B's list turned round twice (`first-the-same`, for each page). Only counts tell them apart.

## 4. Counts

GHC's counters (`-fhpc`), with a process for each schedule. Blocks are ten bits wide, and the query has one more block at the end without conditions. A cell has the number of prices, then the steps for making rows.

| Query | Schedule | CA19B's solver, kept | CA23G's reader, twice | The session |
| --- | --- | ---: | ---: | ---: |
| 60 blocks with one row each | the first answer | 61; 10 | 1; 10 | **1; 10** |
|  | the status | 61; 0 | 61; 0 | **61; 0** |
|  | the status, then the first answer | 61; 10 | 62; 10 | **61; 10** |
|  | a page of 20, then the status twice | 61; 200 | 142; 409 | **61; 409** |
|  | ten pages of 2, the status after each | 61; 200 | 639; 598 | **61; 409** |
|  | all answers and the status | 61; 1623 | 122; 3317 | **61; 3317** |
| 60 blocks without a row | the first answer | 61; 10 | 61; 10 | **61; 10** |
|  | the status | 61; 0 | 61; 0 | **61; 0** |
|  | the status, then the first answer | 61; 10 | 122; 10 | **61; 10** |
|  | a page of 20, then the status twice | 61; 26 | 183; 45 | **61; 45** |
|  | ten pages of 2, the status after each | 61; 26 | 671; 54 | **61; 45** |
|  | all answers and the status | 61; 1023 | 122; 2057 | **61; 2057** |
| The first, with fuel for 30 blocks | the first answer | 61; 10 | 1; 10 | **1; 10** |
|  | the status | 61; 0 | 31; 0 | **31; 0** |
|  | the status, then the first answer | 61; 10 | 32; 10 | **31; 10** |
|  | a page of 20, then the status twice | 61; 200 | 82; 409 | **31; 409** |
|  | ten pages of 2, the status after each | 61; 200 | 339; 598 | **31; 409** |
|  | all answers and the status | 61; 300 | 92; 630 | **61; 630** |

- **The session's numbers are predicted from the schedule**, by an account in Python that knows only the rows and the prices. The runner demands them exactly: prices, first rows of blocks, and rows.
- **No row is made for a status**, and no step of the solver.
- **The solver makes the same steps in the session as with CA19B's outcome**, in every schedule.
- **For all rows of a wide block the session takes twice as many steps** as the lazy list. CA23G found the same. It isn't visible in the times.
- **The control that turns the list round twice** makes every row for the first answer: 1,623 steps instead of 10.

## 5. Times

An Intel Xeon at 2.30 GHz, nothing else running, normal optimisation, a fresh process for each run, one warm-up and seven interleaved rounds. Each output was compared, and no run was stopped. Median milliseconds with the range, about 3 ms of it being the start.

| Query | Schedule | CA19B's solver, kept | CA23G's reader, twice | The session |
| --- | --- | ---: | ---: | ---: |
| 60 blocks with one row each | the first answer | 11.9 (11.5 to 12.0) | 3.4 (3.2 to 3.4) | **3.4** (3.2 to 4.1) |
|  | the status | 11.8 (11.4 to 12.8) | 12.0 (11.8 to 12.1) | **12.0** (11.9 to 15.0) |
|  | the status, then the first answer | 11.8 (11.5 to 14.6) | 12.0 (11.9 to 12.6) | **12.1** (11.7 to 12.2) |
|  | a page of 20, then the status twice | 12.4 (11.8 to 14.3) | 21.0 (20.8 to 21.5) | **12.6** (12.3 to 12.9) |
|  | ten pages of 2, the status after each | 12.6 (12.4 to 12.8) | 58.3 (57.7 to 83.1) | **12.5** (12.0 to 12.8) |
|  | all answers and the status | 17.2 (16.3 to 17.7) | 25.6 (25.1 to 26.1) | **17.3** (16.6 to 21.7) |
| 60 blocks without a row | the first answer | 13.2 (12.7 to 13.6) | 13.0 (12.9 to 13.7) | **13.1** (12.9 to 15.7) |
|  | the status | 11.8 (11.5 to 12.4) | 11.9 (11.7 to 18.8) | **12.0** (11.4 to 12.3) |
|  | the status, then the first answer | 13.1 (12.8 to 13.3) | 21.4 (21.2 to 22.3) | **13.1** (13.0 to 16.1) |
|  | a page of 20, then the status twice | 13.2 (12.9 to 13.6) | 30.0 (29.7 to 30.1) | **13.4** (12.9 to 13.9) |
|  | ten pages of 2, the status after each | 13.2 (13.0 to 16.0) | 63.5 (62.9 to 65.4) | **13.1** (13.0 to 17.6) |
|  | all answers and the status | 17.1 (16.1 to 20.5) | 25.4 (24.5 to 28.1) | **16.8** (16.1 to 18.5) |
| The first, with fuel for 30 blocks | the first answer | 11.9 (11.4 to 14.5) | 3.3 (3.1 to 3.3) | **3.2** (3.1 to 3.5) |
|  | the status | 11.9 (11.3 to 12.0) | 4.3 (3.8 to 4.5) | **4.4** (3.9 to 4.4) |
|  | the status, then the first answer | 11.7 (11.3 to 12.7) | 4.4 (4.3 to 4.4) | **4.4** (3.8 to 4.4) |
|  | a page of 20, then the status twice | 11.9 (11.8 to 12.3) | 6.1 (6.0 to 6.3) | **4.4** (4.3 to 5.2) |
|  | ten pages of 2, the status after each | 12.1 (11.8 to 12.5) | 15.0 (14.5 to 15.3) | **4.9** (4.3 to 5.2) |
|  | all answers and the status | 12.4 (12.1 to 12.6) | 13.3 (13.1 to 13.6) | **12.3** (11.7 to 12.8) |

With one wide block and no others all three take the same time in every schedule. After the status the session holds 0.32 MB live, for the decisions of 60 blocks, where CA19B's outcome holds 0.23. The other numbers are in `measured.txt`.

## 6. What was checked

- **Outputs before counts.** 160 queries, 79 of them cut, each with 158 schedules in five ways: 126,400 requests. The schedules are all those of up to three requests from the status, empty pages, pages of one and two, and all answers, and two longer ones.
- **Closed cases** in Agda: pages with a status in between, a page beyond the end, a cut that lies ahead, a block that is paid behind one that isn't, conditions that can't hold, and what the session holds after a status.
- **Two refused files**, each with an accepted twin. `StatusSoFar` gives the status of the blocks that were read. `ForgetsPaid` loses the blocks that the status has priced.

## 7. Limits

- **CA19B's plans only.**
- **"Each block at most once" is counted and not proved.** The proof says that a repeated question leaves the session as it is. The runner demands the exact number in 24 combinations.
- **The counts are of this Agda and this GHC.** The proofs don't depend on either.
- **A session is a value.** If its user goes on from an old one, the work behind it is done again, unless the compiled program still holds it.

## 8. Recommendation

1. **Use the session where a user may stop early or asks for the status late.** It is never slower here than CA19B's outcome, beyond the range of the measurements.
2. **Keep the outcome where both parts are always wanted.** It is simpler.
3. **Don't build pages from CA23G's `ask` and `later-on`.** They are for proofs.

No decision of Tim's is needed for this step to land.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca24i/run.py check'`, about five minutes.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca24i/run.py measure 7 <raw.csv>'`, on an idle machine. The samples are in `agda/ca24i/raw.csv`, the summary in `measured.txt`.
- `agda/caf2/run.sh roots $(cat agda/ca24i/roots.txt)`: exit 0.
- `python3 agda/caf3/gate.py inventory --base 01be3ec847ba15075c2f918e327ed5881e20bc81`: passed.
- `agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Trusted: Agda, GHC, its counters, and the runner's account in Python.
