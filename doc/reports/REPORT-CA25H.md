# Report: step CA25H (pages in the order of the request, as fuel grows)

26 December 2026 · Claude for Timothy Barbour · Brief: CA25H in `doc/TASK-AGDA-CA25.md` · Trace [`doc/trace/CA25H.md`](../trace/CA25H.md) · Base `a5558f9c4fc1f028983c2952829f9404ea8a0f84` · Sources [`agda/clients/CA25H/`](../../agda/clients/CA25H), [`agda/test/refused/CA25H/`](../../agda/test/refused/CA25H), [`agda/ca25h/`](../../agda/ca25h)

## 1. Answer

**A page in the order of the request keeps its rows as fuel grows.** With the request, the earlier decisions, the offset and the length fixed, CA24L's page has the same assignment at each place at every fuel (`same-rows`). No coverage is needed. The tree doesn't matter either: another tree gives the same rows.

**Only halted rows change** (`at-place`). A row that won or failed keeps its end and its route. A halted row keeps its route as the beginning of a longer one, and may then win, fail or be halted again. A page without a halted row is final (`final`).

**A page can be brought up to date without touching the finished rows.** `Follow.opened` saves for each row where its path stopped. `Follow.refreshed` copies the finished rows and goes on with the halted ones. The result is exactly the page that a new start with all the fuel gives (`refreshed-opened`, `refreshed-slice`).

**Coverage is needed for one thing only:** that the table is a list of all completions of the tree's paths, each once, at each fuel (`completions-at`).

**Compiled,** eight rows of 256 keys shown at 64 amounts of fuel take 77 ms, against 2,292 ms by making the page anew each time. For a page that is shown once there is no gain and no loss.

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. What is stable, and what isn't

| Coordinate | With more fuel | Name |
| --- | --- | --- |
| Place in the request's order | The same row, for every request | `same-rows`, `the-rows` |
| End and route of a row that won or failed | The same | `fate-changes` |
| Route of a halted row | Kept as a beginning. One unit more adds at least one draw | `fate-changes`, `halted-grows` |
| End of a halted row | Won, lost or halted again. All three occur | `each-change`, `two-units` |
| Number among the successes | **Can shift.** The old successes stay, in their order, but new ones come between them | `winners-stay`, `success-shift` |
| Place on CA23H's page of the paths | **Can hold another row** | `path-page-moves` |

A halted path has spent all its fuel (`halted-spent`), so one unit more is what it was waiting for.

## 3. What is proved

| Statement | Needs coverage | Name |
| --- | --- | --- |
| A saved path shows CA20C's `fate` | No | `walked-fate` |
| Going on with `g` units equals having had `f + g` from the start, also in what is saved | No | `further-walked` |
| The saved page shows CA24L's `slice` | No | `opened-slice` |
| Brought up to date, it equals the page saved with `f + g` | No | `refreshed-opened`, `refreshed-slice` |
| Place by place: the same row, and an end that changes only as in section 2 | No | `at-place` |
| A page without halted rows is final | No | `final` |
| The earlier successes are the later ones with some left out, in the same order | No | `winners-stay` |
| The table is a permutation of the completions of the tree's paths, at every fuel | Yes | `completions-at`, from CA24L |

Since `refreshed-opened` is an equation between saved pages, steps can be repeated: many small steps equal one large one.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| Three rows of CA24L's `opposed`, with 1, 2 and 3 units | The same rows; routes grow at their ends, `z` before `y` | `one-unit`, `two-units`, `three-units`, `in-two-steps` |
| A finished row, one that will fail, one that will win | Each ends as it should, and nothing changes after that | `each-change` |
| Across the end, past it, and length zero | One row, none, none | `edges` |
| A key requested twice, another decided before | Two rows, right ends | `repeated` |
| Positions 4 and 5 of `three` with 1 and 2 units | The path page changes its second row, the request's page doesn't | `path-page-moves`, `request-page-stays` |
| The first of four winners with one unit more | It is the third of six | `success-shift` |
| The request leaves a drawn key out | The rows still stay, but result 2 is never shown, while the paths' table has each row twice | `uncovered` |
| 64 keys, the last two rows | Halted, then won; past the end nothing | `wide-page` |

**Two wrong updates,** each with a passing neighbour:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| Start a halted row again with the new units only | `not-again`, `StartedAgain` | Nothing had been spent, or the new units are enough alone |
| Go on, but show only the new part of the route | `not-new-part` | Nothing had been spent. The ends are right in the example |

The refused file `PathPage` claims that the path page keeps its rows. Both refused files hold an accepted twin.

**Tested by hand, not in CI.** Nine faults were put into copies of `Follow`, and Agda refused the proofs each time: a unit too many, the waiting draw taken for free, the old route dropped, the two parts of the route exchanged, the false decision added on the true side, a failed row's route dropped, an offset one too far, a failure shown as halted, and the earlier decisions forgotten in the update.

## 5. Compiled

[`agda/ca25h/run.py`](../../agda/ca25h/run.py) compares the program with an account in Python that follows each assignment from its start at each amount of fuel. **18,591 requests with 55,790 pages agree,** brought up to date and made again, and CA23H's pages agree with the account sorted by paths. The account itself also checks that no row moves and no finished end changes. In 1,566 requests the page of the paths gets other rows. Starting again with the new units is wrong in 2,547 requests, and showing only the new part of the route in 3,363.

**What one request enters,** by GHC's own counting. The tree draws its keys in order and goes on only after true, so the first rows finish at once and the last ones need all its draws:

| Request | Way | Draws passed | Steps to make rows |
| --- | --- | --- | --- |
| 64 rows, halted until the end, 1 to 16 units in 15 steps | Brought up to date | 1,984 | 65 |
| | Made again | 9,664 | 1,040 |
| 64 rows, all finished, the same steps | Brought up to date | 64 | 65 |
| | Made again | 1,024 | 1,040 |
| 8 rows of 256 keys, 1 to 64 units in 63 steps | Brought up to date | 1,016 | 257 |
| | Made again | 17,144 | 16,448 |

**The finished rows are not visited again:** their 64 draws are those of the first page. For a halted row each step looks once more at the draw it waits for. No engine enters the solver that lists completions.

**Times.** Seven rounds after a warm-up, interleaved, a new process each time, one request in each. Both ways print the whole page after each step. The time is that of the whole process, and starting and stopping alone take 0.72 ms.

| Request | Way | Median ms (least to most) | Allocated MB |
| --- | --- | --- | --- |
| 64 rows, halted until the end, 15 steps | Brought up to date | 15.41 (14.96 to 19.75) | 35.69 |
| | Made again | 40.51 (38.63 to 64.42) | 49.12 |
| 64 rows, all finished, 15 steps | Brought up to date | 9.64 (8.59 to 13.13) | 23.47 |
| | Made again | 30.15 (28.62 to 36.10) | 34.39 |
| 64 rows, 15 units and then 1 | Brought up to date | 8.63 (6.73 to 10.21) | 7.59 |
| | Made again | 10.93 (9.93 to 12.54) | 9.08 |
| 64 rows, no step | Brought up to date | 6.47 (5.99 to 7.29) | 4.59 |
| | Made again | 6.35 (5.78 to 7.62) | 4.57 |
| 8 rows of 256 keys, 63 steps | Brought up to date | 76.96 (75.41 to 101.84) | 74.31 |
| | Made again | 2,292.09 (2,241.84 to 2,484.64) | 137.57 |

Printing is a large part of the small loads. The largest live data are 1.25 MB, in one more run with a small heap. No run was stopped or skipped. All loads are in [`times.txt`](../../agda/ca25h/times.txt), the counts in [`recorded.txt`](../../agda/ca25h/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca25h/raw.csv).

## 6. Limits

- **The finished rows are copied, not skipped.** An update still goes through the page's list once.
- **The old route is copied at each step.** Many small steps on a long route cost its length each time.
- **A saved page holds parts of the tree** and the decisions made on the way. It is a value in memory, and storing it isn't offered.
- **Rows that share a path don't share its work.** Each row is followed alone, as in CA24L.
- `refreshed` needs the same request and earlier decisions as `opened`. The types don't tie them together.
- A page of the successes isn't kept up to date here. Its numbers shift, so a client should hold on to rows, not numbers.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca25h/run.py record'`, then `measure 7 agda/ca25h/raw.csv` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca25h/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base a5558f9c4fc1f028983c2952829f9404ea8a0f84` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** sections 1 to 3 without the costs, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** entries and times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Address a row by its place in the request's order** if a client shows results while fuel still grows.
2. **Save the page and bring it up to date** if more than one amount of fuel will be shown. For a single page CA24L's `slice` is enough.
3. **Never store a number among the successes or a place on the path page** beyond the fuel it was made for.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
