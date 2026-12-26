# Report: step CA26H (a separate budget for ordinary page work)

26 December 2026 · Claude for Timothy Barbour · Brief CA26H in `doc/TASK-AGDA-CA26.md` (#975) · Trace [`doc/trace/CA26H.md`](../trace/CA26H.md) · Base `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b` · Sources [`agda/clients/CA26H/`](../../agda/clients/CA26H), [`agda/test/refused/CA26H/`](../../agda/test/refused/CA26H), [`agda/ca26h/`](../../agda/ca26h)

## 1. Answer

**A saved search can have two budgets.** CA24O's credit bounds the transitions that are made *again*, up to the number in the text. The new *allowance* bounds the *new* ones, which pages add after it. Together they bound all transitions of an opening, whatever the caller asks.

**Nothing changes where the allowance covers the work.** Then what is seen, the replays, and the text to store are those of CA24O's client. It is enough if the allowance covers the sum of the pages' quotas.

**When it runs out, nothing is lost.** The search stands where the last transition left it, and its text can be stored. Opened again with a new allowance, it goes on there.

## 2. What happens when less is left than is asked for

A page asks for k answers within q transitions, and P transitions are left. The search gets the smaller of q and P.

| What comes of it | Reply | Charged |
| --- | --- | --- |
| k answers, or the end of the search | The page, just as with the full quota | the transitions made |
| Neither, and q was at most P | The page with `cut`, as before | q |
| Neither, and q was more than P | `out-of-pages`, with the answers found so far and the number reached | P, so that nothing is left |

So `cut` still means that the caller's own quota ended the page. `out-of-pages` means that the service did.

I didn't refuse a page beforehand because its quota is larger than P. A quota is a bound and not an estimate. A caller who asks for one answer within 1,000,000 transitions, and would get it after 5, should get it with an allowance of 5.

The search with nine transitions has its answers after 3 and 8. These start at the number 3, and replay it first (`Controls`):

| Allowance | Page asked for | Reply | New |
| ---: | --- | --- | ---: |
| 5 | 1 answer within 99 | the answer, number 8 | 5 |
| 4 | 1 answer within 99 | `out-of-pages`, no answer yet, number 7 | 4 |
| 3 | 1 within 2, twice | `cut` at 5, then `out-of-pages` at 6 | 2, 1 |
| 0 | 1 within 99 | `out-of-pages` at 3 | 0 |

From the number 8 with an allowance of 1 the search ends on the last unit. The reply is `exhausted`, and stays so with nothing left. A page for no answers, or within no transitions, is answered in full with an allowance of 0.

## 3. What is proved

For every client of `Saved.Opening`, query, text, store, both numbers, and list of events.

| Statement | Name in `CA26H.Right` |
| --- | --- |
| All replays and the credit left are the credit given. All new transitions and the allowance left are the allowance given | `both-accounts`, `never-more` |
| The new transitions are just how far the number went | `number-is` |
| It is CA24O's client on the same events, with each quota cut down to what was left then: the same seen but for the name of a stopped page, the same replays, the same search afterwards | `recovered` |
| If the allowance covers the new work that CA24O's client does on these events, all is the same, and no page is called `out-of-pages` | `agrees` |
| The sum of the quotas covers that work | `quotas-cover` |
| `out-of-pages` is only said if answers are missing and the full request would have made more transitions than were left. Then nothing is left, and the text for the number reached can be stored | `short-means` |
| A text is refused with Saved's reason, whatever the two numbers | `text-first` |
| A number in range is never refused | `never-refused` |

The new part is `Quota.compared`: the same request with a smaller and a larger quota, for every session of both stores. Either the smaller one was enough, and each larger one gives the same reply and the same session. Or it was spent, answers are missing, and each larger one makes more transitions. It is one induction for both stores.

## 4. Checks that must fail

Each has an accepted twin in the same file.

- `CalledCut`: a page that the allowance stopped, taken for one that the search cut. The twin asks for a quota of 4 instead of 5, and is cut at the same place.
- `QuotaCharged`: a page charged with its quota. The first of two pages makes 3 transitions of 9, and nothing is left for the second.

## 5. The compiled client

`run.py check` uses the coin queries of Saved. No proof is compiled in.

- **Texts.** 33,280 runs print what a second model expects, for both policies, all pairs of stores, and numbers in range and past the end. CA24O's client prints the same on the events with the quotas cut down.
- **Agreement.** In 7,760 cases the allowance covered the new work. There CA24O's client prints the same for the same events.
- **Slices.** 144 searches were made in openings of 1, 4 or 7 new transitions each, every one on the text stored by the one before, 3,000 openings in all. Each gave all answers, in order and once.
- **Refusals.** 935 damaged or foreign texts are refused with Saved's reason, for each of four pairs of numbers. A refused text makes no transition.

**Transitions as GHC counts them.** The same for both policies and all pairs of stores. The first search has nine transitions, the others 126.

| What is done | Credit | Allowance | Again | New | Counted by GHC | Ends with |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Number 8 of nine, two pages | 8 | 1 | 8 | 1 | 9 | exhausted, 9 |
| Number 40, a page of up to 60 | 40 | 20 | 40 | 20 | 60 | out of pages, 60 |
| Number 40, two pages of up to 20, a move after each | 200 | 40 | 180 | 40 | 220 | there, 80 |
| Number 40, one answer within 50, twice | 40 | 50 | 40 | 50 | 90 | out of pages, 90 |
| The same, charged by the quota (wrong) | 40 | 50 | 40 | 31 | 71 | out of pages, 71 |
| Number 40, one credit too few | 39 | 500 | 39 | 0 | 39 | out of credit |
| Number 0, all in one page | 0 | 126 | 0 | 126 | 126 | exhausted, 126 |

**Time.** The number is 56,811, and is replayed first. GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else running, one process for each run, whose start takes 4 ms (3 to 5). "Most live" is from a separate run in which every collection sees all live data. This is for lists. Compressed tries and all samples are in [`agda/ca26h/recorded/`](../../agda/ca26h/recorded).

| What is done | Client | Median ms (range) | Allocated MB | Most live MB |
| --- | --- | ---: | ---: | ---: |
| Opened, a page of 1 | CA24O | 285 (259 to 320) | 588 | 0.5 |
| | allowance 1 | 310 (273 to 358) | 588 | 0.5 |
| 5,000 pages of 1 | CA24O | 376 (319 to 407) | 858 | 1.0 |
| | allowance 5,000 | 327 (315 to 458) | 912 | 1.0 |
| The same, then a move | CA24O | 597 (482 to 709) | 1,528 | 1.2 |
| | allowance 5,000 | 609 (488 to 747) | 1,582 | 1.1 |
| A page of 50,000 | CA24O | 619 (520 to 634) | 989 | 0.5 |
| | allowance 50,000 | 621 (580 to 644) | 989 | 0.5 |
| | allowance 25,000 | 471 (403 to 490) | 800 | 0.5 |

I see no cost of the second account: the ranges overlap, and the live data are the same. The 54 MB more for 5,000 pages come with a longer line of output for each page. The output is put together from the end, and so copies the rest at each line.

That copying misled me at first. CA24O's own driver joins more pieces for each line, and allocates 1,460 MB for the same 5,000 pages. So its client is now timed with this driver's way of printing.

## 6. Limits

- The two numbers bound transitions. They don't bound the number of events, time or memory. Pages for no answers, or for nothing left, are free and can be asked for without end.
- A page during a replay gets the verdict on the replay, and costs nothing.
- What a page added is replayed after a move, and then the credit pays. An allowance alone doesn't say how much credit that takes.
- A stopped page has shown its answers. A caller that asks again after storing gets the next ones, not the same.
- One search at a time. Budgets common to many openings are CA25I's subject, and aren't used here.
- Finite trees and steps of one. The proofs are about the Agda functions. That the compiled client does just this work is a test.

## 7. Recommendation

1. If a service limits saved searches, let it bound new work with an allowance of its own. One common number couldn't tell a caller whether the replay or the reading was too long.
2. Keep `out-of-pages` apart from `cut`. After `cut` it makes sense to ask again at once, and after `out-of-pages` it doesn't.
3. Nothing of Saved needs to change for now.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca26h/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base aa683e364f5bcb4fb99c9f21cb377e7c0590e88b`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca26h/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=aa683e364f5bcb4fb99c9f21cb377e7c0590e88b agda/scripts/check.sh`

The last runs all eight parts, and CI runs the same parts on every head of the pull request.
