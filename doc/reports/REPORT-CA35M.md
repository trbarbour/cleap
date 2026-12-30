# Report: step CA35M (what pages with an answer quota need at a desk that declines)

30 December 2026 · Claude for Timothy Barbour · Brief CA35M in `doc/TASK-AGDA-CA35.md` (#1507) · Trace [`doc/trace/CA35M.md`](../trace/CA35M.md) · Base `7e6261fac493e606c37f0c6597398a549b8a5fa4` · Sources [`agda/clients/CA35M/`](../../agda/clients/CA35M), [`agda/test/refused/CA35M/`](../../agda/test/refused/CA35M), [`agda/ca35m/`](../../agda/ca35m)

## 1. Answer

A saved search is at number T, at the desk of CA32M that declines a page if the number at which it begins isn't free. Each page now stops at its answer quota or at its transition cap, whichever comes first. So where a page begins depends on the search.

**If the trace from T on is known, the exact credit is T + (T + what all pages but the last make).** A trace here is one bit for each transition: does it give an answer? `stops` reads from it where each page stops. That credit is enough, and nothing less is, whatever else the budget has.

**If the trace isn't known, T + (T + all caps but the last) is enough.** Without knowledge of the trace nothing less is: if no answer comes in time, just that is needed. T + N is enough too, with N the end of the search, however many pages there are.

**Without a limit on the number of pages there is no bound.** For each credit there are a trace and a number of pages for which it is too little. With m + 1 equal pages the last one begins at most m caps after T.

**Early answers save credit because they save work.** For two traces of ten transitions, and three pages of one answer within 4, the dense one needs 18 and the silent one 24 from T = 8. But the pages of the dense one make 3 transitions, and those of the silent one all ten.

**More answers never make a page begin later. Earlier answers can.** One answer after 5 transitions lets the third page begin after 5. The same answer after 3 transitions lets it begin after 7: it stops the first page, and nothing stops the second.

## 2. How it works

`CA35M.Traces` has the part that runs. The desk and its caller are unchanged.

| Function | What it gives |
| --- | --- |
| `recorded m s` | the trace of the next m transitions of a session, one at a time. It is shorter if the search ends |
| `stops bs rs` | how many transitions each page makes along the trace |
| `replay-for T bs rs` | CA34M's `replay` for these numbers |
| `replay-any T rs` | CA34M's `replay` for the caps |

**Recording takes the work itself.** So the exact credit is for a search that ran before, or whose trace came with its text. The trace is one bit for each transition.

## 3. What is proved

For every client of Saved, all stores, all ways to write replies, and all lists of pages, also with quotas of 0.

| Statement | Name |
| --- | --- |
| Each page makes in the search what `stops` says, if the trace was recorded for as many transitions as all caps together | `Exact.stop-is`, `later-is`, `stops-are` |
| A page that makes u transitions gives the same as a whole page of u transitions, with the same session behind it | `Exact.as-whole` |
| So the desk says the same for both lists of pages, for every budget that allows all caps as new transitions | `Desk.same-pages`, `same-text` |
| With `replay-for` as credit, and `Others`, the desk says all pages | `Right.all-come` |
| Whoever is told all pages had that much. So had whoever made more than what comes before the last page | `Right.for-replies`, `for-work` |
| With `replay-any`, or with T + N, they come for any trace | `Right.any-trace`, `to-the-end` |
| No page begins later than by the caps, and just there if no answer comes in time | `Last.no-later`, `if-silent` |
| With more answers, at the same places and at others, no page begins later | `Last.earlier`, `less-credit` |
| m + 1 equal pages: the last one begins at most m caps later. No credit is enough for every number of pages | `Last.by-commands`, `no-bound` |

**Room is apart.** `Others` has the commands, the new transitions, CA32M's `Arrives`, and the room for these replies. It is a premise of what is enough. `for-replies` and `for-work` hold for any room.

**Exhaustion is apart.** The page that brings the last answer still says `cut`. Only a page that goes on to the last transition says `exhausted`. A page after the end makes nothing, and yet its reply needs T + N.

**Not proved:** the least room, time, and live data.

## 4. Small cases

CA33M's search has 18 transitions, with answers after 6, 8, 15 and 17. The text is at 8. All that is expected is written by hand in `Controls`, and the desk's replies for all pairs of stores.

| Case | What is seen |
| --- | --- |
| Three pages of one answer within 4 | they make 4, 3 and 2. 23 is enough, with 22 the third is declined, and the caps say 24 (`three-pages`, `three-by-answers`) |
| Whole pages of 4, 3 and 2 | the same replies (`as-whole-ones`) |
| Ten transitions, dense and silent | 18 and 24 (`two-traces`). Five pages come to the end of the dense one, and need 23 (`all-ten`) |
| One answer after 3 or after 5 | the earlier one needs more (`not-by-number`) |
| All answers there at 17 | `cut`. The next page makes one transition and says `exhausted` (`not-over`) |
| Five such pages, the last at the end | 26 is enough, the caps say 32, and with 25 a page is declined (`to-the-end`, `by-the-rules`) |
| A page that wants no answer | makes nothing (`wants-none`) |

**Checks that must fail,** each with an accepted neighbour in the same file: `OneUnitLess`, three pages with 22, which come with 23. `SparseAsDense`, the dense trace's credit for the silent one. `LastAnswer`, the page with the last answer as the end of the search.

## 5. The compiled client

`run.py check` compares the client with CA30M's model of the desk, which has no rule for credit, and with a second count of `stops` by places of answers. No proof is compiled in.

- **19,278 pairs of a trace and a list of pages,** from all traces of up to 5 transitions. No page began later than by the caps. More answers made the last page begin sooner in 12,852 comparisons, and later in none. As many answers in earlier places made it begin later in 264.
- **300 drawn lists of pages in real searches.** The least credit with which the model sends all of them, found by trying each, is `replay-for` of the trace. In 122 it is less than the caps say. The client records the same traces.
- **3,562 runs** print what is expected, with just enough and with less of the credit, the commands, the new transitions and the room. Whole pages of the same lengths print the same.
- **Transitions, as GHC counts them,** from 50 in a search of 126 with answers after 33, 71 and 104:

| Pages: answers within transitions | They make | Credit | Replayed | New | Counted |
| --- | --- | ---: | ---: | ---: | ---: |
| three of 15 within 15 | 15, 15, 15 | 130 | 50 | 45 | 95 |
| three of 1 within 15 | 15, 6, 15 | 121 | 50 | 36 | 86 |
| the same | 15, 6, declined | 120 | 50 | 21 | 71 |
| three of 2 within 15 | 15, 15, 15 | 130 | 50 | 45 | 95 |
| six of 1 within 40 | 21, 33, 22, 0, 0, 0 | 176 | 50 | 76 | 126 |
| the same | 21, 33, 22, declined | 175 | 50 | 76 | 126 |
| recording the trace to the end | | | 50 | 76 | 126 |

**Time and memory.** T is 56,811. Five pages of one answer within 10,000 make 2,138 transitions each. The credit is 122,174, and the caps say 153,622. GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 4 ms (3 to 5). No run was stopped by a limit. All samples are in [`agda/ca35m/recorded/`](../../agda/ca35m/recorded).

| Stores | Asked for | Median ms (range) | Allocated MB | Most live MB | Symbols sent |
| --- | --- | ---: | ---: | ---: | ---: |
| lists | five pages of one answer | 325 (315 to 550) | 672 | 0.5 | 105 |
| lists | five whole pages of 2,138 | 340 (313 to 521) | 672 | 0.5 | 105 |
| compressed | five pages of one answer | 181 (175 to 315) | 714 | 0.7 | 105 |
| compressed | five whole pages of 2,138 | 179 (175 to 186) | 714 | 0.7 | 105 |
| lists | the trace of these 10,690 transitions | 324 (319 to 342) | 762 | 0.8 | 10,691 |

The ranges of both kinds of pages overlap. Recording takes as long as the pages themselves. "Most live" is from a separate run in which every collection is a complete one (`-G1`).

## 6. Limits

- The exact credit needs a trace as long as all caps together, or one to the end of the search.
- The desk must be allowed the sum of the caps as new transitions, though the pages may make fewer.
- The room depends on the answers. No rule for it is given.
- The trace belongs to one query, one first limit and one place in the search. Nothing here checks that a trace that someone sends is the right one.
- One family of queries for the runs, and one compiler.

## 7. Recommendation

1. Use `replay-any` if nothing is known. It is safe, and no smaller number is.
2. Use T + N if the end N is known and many pages are planned.
3. Use `replay-for` only where a trace exists already. To record one for this purpose takes the work that the pages would do.
4. Don't estimate the credit from the number of answers alone. Where they are matters, and in no simple way.
5. Nothing in Saved is changed, and no adoption is proposed.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca35m/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 7e6261fac493e606c37f0c6597398a549b8a5fa4`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca35m/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=7e6261fac493e606c37f0c6597398a549b8a5fa4 agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request. It was not run here.
