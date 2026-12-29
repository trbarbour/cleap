# Report: step CA33M (pages for a fixed replay credit and a longest page)

29 December 2026 · Claude for Timothy Barbour · Brief CA33M in `doc/TASK-AGDA-CA33.md` (#1378) · Trace [`doc/trace/CA33M.md`](../trace/CA33M.md) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` · Sources [`agda/clients/CA33M/`](../../agda/clients/CA33M), [`agda/test/refused/CA33M/`](../../agda/test/refused/CA33M), [`agda/ca33m/`](../../agda/ca33m)

## 1. Answer

A saved search is at number T. It goes on at CA32M's second desk, which declines a page if the number at which it begins isn't free. No page may make more than L transitions, and D more are wanted.

**The least credit is T + max(T, T + D − L).** T of it is for the replay, which is charged once. The rest has to be free when the last page begins. It needs **⌈D / L⌉ pages** and so two more commands, and D new transitions. With these three, and room for the replies, D transitions come. With less of any of them, no pages of at most L make D, whatever they are. Both are proved.

**The short page has to come first.** If D isn't a multiple of L, one page is shorter. With that one at the end, the last page begins later than it has to, and up to L − 1 more credit is needed. For 45,000 transitions by pages of 10,000 that is 5,000 more.

**A caller who doesn't know the end loses nothing by it, once the credit is given.** With a credit C of at least 2 T it comes to number C − T + L, or to the end if that is before. No pages of at most L lead further in any search, also if the end is known. The commands and the new transitions can stop it earlier. What it can't know is whether C is enough. The status of the last page tells: `exhausted`, or that there is more.

## 2. How it works

`CA33M.Planning` has four functions. The desk and its caller are CA32M's, unchanged.

| Function | What it gives |
| --- | --- |
| `lengths D L` | the first page of 1 to L transitions, and then full ones |
| `least T D L` | the three numbers above |
| `planned T D L b` | the pages, if the budget b has these three. Otherwise what they have to be. If nothing is left it says so, and no desk is needed. With L = 0 there are no pages |
| `as-far T L b` | without a known end: the pages for `most T L b` transitions. That is the smallest of C − T + L − T, of L times the commands left for pages, and of the new transitions that are allowed. It is 0 if C is less than 2 T |

**The premises are apart.** Credit, commands and new transitions are numbers that a caller knows before. The room isn't: it depends on the answers. `Room-for` says how much is enough for given pages. Reading, places and the room for the first two replies are CA32M's `Arrives`.

## 3. What is proved

This holds for every client of Saved, all stores and all ways to write replies. N is the end of the search.

| Statement | Name in `CA33M.Right` |
| --- | --- |
| With the three numbers of `least`, `Arrives` and `Room-for`, the desk says that the text is opened, that it is at T, and then just the planned pages. T are replayed in all. The search comes to T + D, or to N if that is less | `comes` |
| At a desk that declines pages: if any pages of at most L make D transitions or more, the budget has all three numbers of `least` | `needed` |
| So the answer of `planned` is right in both cases | `these-come`, `short-never` |
| Without a known end, `as-far` comes to T + `most`, or to N if that is less | `goes-as-far` |
| No pages of at most L come further with that budget | `no-further` |
| If the last status is `exhausted` the search is at N. If it is `cut`, all that was planned was made and there is more | `last-word` |

`needed` and `no-further` have no premise on the room, the places, the input or the text's limit. They hold however the attempt ends. `comes` also holds at a desk that keeps the old search, but there T is enough as credit (CA32M). `Lengths.fewest` says that no division has fewer pages.

**Not proved:** that `Room-for` is the least room, time, and live data.

## 4. Small cases

The search has 18 transitions, with answers after 6, 8, 15 and 17. The text is at 8, and L is 4. Plans and replies are written by hand in `Controls`, for all pairs of stores.

| Wanted | Pages | Least credit, commands, transitions | What is seen |
| ---: | --- | --- | --- |
| 0 | none | | nothing is left, and no desk is needed (`nothing-to-do`). Opened all the same, it is only replayed (`opened-only`) |
| 4 | 4 | 16, 3, 4 | one page (`one`) |
| 8 | 4, 4 | 20, 4, 8 | an exact multiple (`two`) |
| 9 | 1, 4, 4 | 21, 5, 9 | one more needs one more of all three (`two-and-one`) |
| 10 | 2, 4, 4 | 22, 5, 10 | all to the end (`all`) |

- **One less.** With a credit of 21 for 10 the plan is refused (`short-credit`), and the last page would be declined (`one-less`). So also with one command or one transition less.
- **The short page last.** 4, 4 and 2 need 24. With 23 the last one is declined (`short-one-last`).
- **No known end.** A credit of 19 leads to 15, and the status says that there is more. With 23 it leads to the end, and the status says so (`not-known`).

**Checks that must fail:** `ShortOneLast`, the pages 4, 4 and 2 with a credit of 22. `OneLess`, the plan with 21. `OneFurther`, ten transitions without a known end, with 21.

## 5. The compiled client

`run.py check` compares the client with a model of the desk (CA30M's) on Saved's coin queries. The best plans are found there by trying all divisions into pages. No proof is compiled in.

- **Plans.** For 300 triples of T, D and L no division is better than the plan, and what is named as missing is the least of all divisions.
- **Known targets.** 6,579 runs print what is expected. In 600 cases with just enough all comes. 1,796 budgets with one less of one number are refused, and the model doesn't come there with them either. Also covered are small rooms, damaged texts, other queries, and targets beyond the end.
- **No known end.** 1,500 runs come as far as the best of all lists of pages. Credit, commands and new transitions each stop some.
- **Transitions, as GHC counts them.** T are made again, once, and each new one once. For a search of 126 from 50 on, by pages of 15:

| Wanted | Credit | Replayed | New |
| ---: | ---: | ---: | ---: |
| 15 | 100 | 50 | 15 |
| 15 | 99 | 50 | 0 |
| 45 | 130 | 50 | 45 |
| 46 | 131 | 50 | 46 |
| 46 | 130 | 50 | 31 |
| 76, the end | 161 | 50 | 76 |

**Time and memory.** T is 56,811 and D is 45,000. GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 4 ms (3 to 5). No run was stopped by a limit. All samples are in [`agda/ca33m/recorded/`](../../agda/ca33m/recorded).

| Pages | Credit needed | Lists: median ms (range) | Allocated MB | Most live MB | Compressed: median ms (range) | Symbols sent |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| one | 113,622 | 627 (483 to 877) | 943 | 0.5 | 299 (250 to 632) | 155 |
| five, the short one first | 148,622 | 595 (481 to 717) | 944 | 0.5 | 333 (255 to 503) | 202 |
| five, the short one last | 153,622 | 577 (480 to 710) | 944 | 0.5 | 331 (275 to 573) | 202 |
| 45 of 1,000 | 157,622 | 557 (492 to 1,010) | 948 | 0.5 | 353 (318 to 557) | 683 |
| 450 of 100 | 158,522 | 590 (491 to 824) | 988 | 0.6 | 313 (281 to 474) | 5,560 |

The ranges overlap, so no difference in time is shown between these pages. Short pages cost credit and room. A plan alone takes 22 ms for 100,000 pages and 176 ms for a million, the start of the process included. "Most live" is from a separate run in which the collector works very often.

## 6. Limits

- The target is a number of transitions. A caller who wants a number of answers doesn't know it.
- The credit is only set aside while a page is made. It isn't used up by it, but it has to be there.
- If a planned page runs past the end, the pages after it are still asked for. They make nothing, and each costs a command and a reply.
- One family of queries for the runs, and one compiler.

## 7. Recommendation

1. Choose the longest page that the caller can wait for. That is what lowers the credit.
2. Make the short page first.
3. Without a known end, use `as-far`, and look at the last status.
4. Nothing in Saved is changed, and no adoption is proposed.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca33m/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 5a3df3da925f27308e7ec899c02aec2e32423e3e`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca33m/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=5a3df3da925f27308e7ec899c02aec2e32423e3e agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request. It was not run here.
