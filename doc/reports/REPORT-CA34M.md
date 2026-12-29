# Report: step CA34M (what any list of pages needs, and all lists of least credit)

29 December 2026 · Claude for Timothy Barbour · Brief CA34M in `doc/TASK-AGDA-CA34.md` (#1439) · Trace [`doc/trace/CA34M.md`](../trace/CA34M.md) · Base `792233c37b65f754441c27bf58c994f6867b4e09` · Sources [`agda/clients/CA34M/`](../../agda/clients/CA34M), [`agda/test/refused/CA34M/`](../../agda/test/refused/CA34M), [`agda/ca34m/`](../../agda/ca34m)

## 1. Answer

A saved search is at number T. It goes on at CA32M's second desk, which declines a page if the number at which it begins isn't free. The caller has fixed the lengths of its pages before, each at least 1. Such a list is a schedule here.

**A schedule needs T + (T + all lengths but the last) as credit.** The first T is for the replay. The rest has to be free when the last page begins. This is enough, and nothing less is, whatever else the budget has.

**The schedules of least credit are just those whose last page is as long as it can be:** L, or D if D is less. D is the work in all and L the longest page. What comes before may be in any order, and in any number of pages. For D = 9 and L = 4, `1, 4, 4` and `4, 1, 4` both need 21 from T = 8. `4, 4, 1` needs 24. `1, 1, 1, 1, 1, 4` needs 21 again, but more commands.

**The first page can be a full one from three pages on,** with the least credit and the fewest pages. With two pages it is what the last one leaves, D − L. More pages don't help: none of the least credit has a longer first page. `early` gives such a schedule: a full page, then the short one, then full ones.

**An early end lowers what is needed.** Pages that begin at the end or after it make nothing. For all the work, only the pages that begin before the end count. For all replies, T + N is always enough, with N the end. A page after the end is still declined without that, though it would make nothing.

## 2. How it works

`CA34M.Schedules` has the part that runs. The desk, its caller and CA33M's `least` and `lengths` are unchanged.

| Function | What it gives |
| --- | --- |
| `replay T ns` | T + (T + `before ns`), and T alone for no pages |
| `early D L` | L, then `lengths (D − L) L`, if D is more than 2 L. Otherwise `lengths D L` |
| `first-most D L` | the smaller of D − L and L if D is more than L, and otherwise D |

## 3. What is proved

For every client of Saved, all stores and all ways to write replies. `Schedule D L ns` says that ns are lengths from 1 to L, D in all.

**One schedule** (`CA34M.Right`):

| Statement | Name |
| --- | --- |
| With `replay T ns` as credit, and `Others`, the desk says all pages. T are replayed, and D are made, or all to N | `all-come`, `makes` |
| T + min(T + `before ns`, N) is enough for that, too | `at-the-end` |
| Whoever is told all pages had that much | `for-replies` |
| Whoever made more than some first pages make had T, and the number after those pages, as credit | `for-work` |
| So if the last page made anything, `replay T ns` was there | `for-all-work` |

`Others` has the commands, the new transitions, CA32M's `Arrives`, and the room for these replies. It is a premise of the first two only. The last three hold for any room, commands, places and input, and however the attempt ends. They ask only that the budget allows as many new transitions as the schedule wants.

**All schedules of D by at most L**, with D at least 1:

| Statement | Name |
| --- | --- |
| None needs less than CA33M's `least`. One needs just that if and only if its last page is min(D, L) | `least-ones`, from `Cheapest.no-cheaper`, `only-these`, `cheapest` |
| Any schedule of D − L, with L behind it, is one of these | `Cheapest.any-before` |
| `early` is a schedule of least credit, with as few pages as any, and its first page is `first-most` | `Cheapest.early-is`, `no-fewer` |
| It comes with the credit of `least` | `early-comes` |
| Whoever makes D with no more than that credit has no longer first page | `best-first` |

**No work.** Then there is one schedule, without pages, and it needs T. `least` says 2 T there, which is too much, but CA33M's `planned` never uses it: it says that nothing is left. With L = 0 there is no schedule for any work (`Cheapest.no-work`, `nothing-fits`).

**Not proved:** the least room, time, and live data.

## 4. Small cases

The search has 18 transitions, the text is at 8, and L is 4. All that is expected is written by hand in `Controls`, and the desk's replies for all pairs of stores.

| Case | What is seen |
| --- | --- |
| 1, 4, 4 and 4, 1, 4 | both come with 21, and with 20 both lose the last page (`two-tie`, `both-come`, `neither-comes`) |
| 4, 4, 1 | with 23 the last page is declined, and 24 is enough (`one-loses`, `third-needs-more`) |
| 4, 4, 4, 4, beyond the end | 24 is enough for all the work. The fourth page makes nothing and is declined. With 26 it comes, and the rule for an open end says 28 (`past-the-end`) |
| `early` for 9, 7, 12, 8 and 3 | 4, 1, 4; then 3, 4; 4, 4, 4; 4, 4; and 3 (`chosen`, `of-two`, `a-multiple`, `one-page`) |
| No work, and L = 0 | no pages, and T as credit (`no-work`, `nothing-asked`, `no-cap`) |

**Checks that must fail,** each with accepted neighbours in the same file: `ShortLast`, 4, 4, 1 with the credit of the other two. `LongFirst`, a full first page for 7, which is right for 8. `AfterTheEnd`, the page after the end with 25, which comes with 26.

## 5. The compiled client

`run.py check` compares the client with CA30M's model of the desk, which has no rule for schedules. No proof is compiled in.

- **All 1,386 schedules** of 1 to 9 transitions by pages of at most 1 to 5: the least credit with which the model makes all is the rule's. The 172 cheapest are just those with the longest last page. `early` is one of them, with the fewest pages and the longest first page of all.
- **300 drawn schedules**, in 60 of them the search is over before the last page begins. There all replies need more than all the work. 1,593 runs print what the model says, with just enough and with less of the credit, the commands, the new transitions and the room.
- **Transitions, as GHC counts them,** from 50 in a search of 126:

| Schedule | Credit | Replayed | New | Counted |
| --- | ---: | ---: | ---: | ---: |
| 1, 15, 15 | 116 | 50 | 31 | 81 |
| 15, 1, 15 | 116 | 50 | 31 | 81 |
| 15, 15, 1 | 116 | 50 | 30 | 80 |
| 15, 15, 1 | 130 | 50 | 31 | 81 |
| 40, 40, 40 | 140 | 50 | 76 | 126 |
| 40, 40, 40 | 176 | 50 | 76 | 126 |

**Time and memory.** T is 56,811 and D is 45,000. GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 4 ms (4 to 5). No run was stopped by a limit. All samples are in [`agda/ca34m/recorded/`](../../agda/ca34m/recorded).

| Schedule | Credit | Lists: median ms (range) | Allocated MB | Most live MB | Compressed: median ms (range) | Symbols sent |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 5,000 and four of 10,000 | 148,622 | 594 (570 to 598) | 944 | 0.5 | 333 (308 to 355) | 202 |
| 10,000, 5,000 and three of 10,000 | 148,622 | 608 (587 to 643) | 944 | 0.5 | 322 (310 to 335) | 202 |
| four of 10,000 and 5,000 | 153,622 | 598 (582 to 613) | 944 | 0.5 | 328 (310 to 346) | 202 |
| 350 of 100 and 10,000 | 148,622 | 611 (597 to 624) | 978 | 0.6 | 352 (329 to 403) | 4,354 |

The order of the pages makes no difference in time that shows here. "Most live" is from a separate run in which every collection is a complete one (`-G1`).

## 6. Limits

- The first page is the longest in transitions. That it has the most answers isn't said.
- The room depends on the answers, so two schedules with the same credit can need different room.
- Pages ask for as many answers as transitions, as in CA33M. One that stops at an answer can begin the next page earlier.
- One family of queries for the runs, and one compiler.

## 7. Recommendation

1. Keep the last page the longest, and put the others in any order.
2. Use `early` instead of `lengths` if the first reply should bring as much as it can. The credit, the commands and the work are the same.
3. Don't ask for pages after the end. The status of each reply tells when that is.
4. Nothing in Saved is changed, and no adoption is proposed.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca34m/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 792233c37b65f754441c27bf58c994f6867b4e09`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca34m/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=792233c37b65f754441c27bf58c994f6867b4e09 agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request. It was not run here.
