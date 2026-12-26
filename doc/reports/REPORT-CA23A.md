# Report: step CA23A (when it pays to keep a session between pages)

26 December 2026 · Claude for Timothy Barbour · Brief CA23A in `doc/TASK-AGDA-CA23.md` (#813) · Trace [`doc/trace/CA23A.md`](../trace/CA23A.md) · Base `ebae456899639f7dd39a180768dd92b1036548c9` · Sources [`agda/clients/CA23A/`](../../agda/clients/CA23A), [`agda/test/refused/CA23A/`](../../agda/test/refused/CA23A), [`agda/ca23a/`](../../agda/ca23a)

## 1. Answer

**Keep the session while pages are being read. Discard it only before a long wait.** Discarding never changes a page, and it frees the search's memory until the next request. But that request then makes all earlier transitions again.

- **Discarding after every page costs the square of the pages.** 2,000 pages of one transition took 2.0 million transitions and 441 ms, against 2,000 and 9 ms with the session kept.
- **The cost stays small if the discards are far apart.** If the number of transitions at least doubles from one to the next, all replays together make at most twice the last number. A client can enforce that with one comparison.
- **Such rare discards hardly save memory for a steady reader.** The session is back at the next request and stays. Between two pages, the mean of the live data fell by about 10% at most. So the doubling rule limits the cost of discards that a pause calls for. It is no reason to discard.
- **The peak never falls.** The search has to be rebuilt in full before the next page.

**A request for nothing isn't free.** With the session discarded, asking for no answers, or allowing no transitions, still makes the whole prefix again.

## 2. The client

After each page a policy decides to keep the session, or to discard it and name the store to go on with. It sees the number of transitions so far and a state of its own.

| Policy | Decision |
| --- | --- |
| `by-list` | Explicit, one for each page |
| `never`, `always` | Keep, or discard, after each page |
| `geometric` | Discard if the number is at least twice that of the last discard |

Each page shows its answers, the number, the status, and the transitions that were made again for it. The number contains new transitions only.

## 3. What is proved

For every finite tree, first limit, policy, pair of stores and list of requests. "The number" is that of all new transitions so far.

| Statement | Name in `CA23A.Exact` |
| --- | --- |
| Answers, numbers and statuses are those of one search on the list that never stopped | `same-pages`, `all-pages` |
| What is made again is exactly the sum of the numbers at which a request found the session discarded. No store occurs in that sum | `extra`, `all-extra` |
| n pages of one transition, each discarded: n(n − 1)/2 transitions again, if the search has n | `quadratic`, `twice-triangle` |
| For every n there is a search that has them | `path-long` |
| If each of these numbers is at least twice the one before, the sum is at most twice the number at the end | `linear` |
| `geometric` always meets that condition, so its cost is at most twice the number at the end | `geometric-doubles`, `geometric-linear` |

With the new transitions, the geometric client makes at most three times the work of one that keeps its session. A discard after the last page has no reader and costs nothing: it isn't in the sum.

The condition starts from 0, so a discard before the first transition doesn't matter. Two equal positive numbers in a row violate it. That is the case of the requests for nothing.

## 4. Small examples

By `refl`, with every page written by hand. `deep` has nine transitions, and its answers come after 3 and 8.

| Case | Name | Result |
| --- | --- | --- |
| Early answers, quota 100, a discard after the first page | `mixed`, four pairs of stores | Numbers 3, 8, 9. Made again: 0, 3, 0 |
| A discard after each page | `each`, four pairs | Made again: 0, 3, 8 |
| A last discard without a reader | `last-discard` | The same as without it |
| Three requests for nothing | `zero-work` | 3 transitions again for each. None if the session is kept |
| The same, geometric | `zero-work-once` | 3 transitions again, once |
| Nine pages of one transition | `by-ones`, `by-ones-halving` | 36 again if each is discarded, 15 if geometric |

**Wrong counts lose answers.** A client that saves the sum of its quotas skips the answer 1 (`wrong-quota`). So does one that counts replayed transitions as new (`wrong-replay`).

**Three refused files, each with an accepted twin:** `QuotaSaved`, `ReplayCounted`, and `NotDoubling`, which claims the condition for 1, 2, 3, 4.

## 5. The compiled clients

`run.py check` compares them with a model in Python, one list of transitions without sessions. 1,254 runs print what the model expects. No proof is compiled in. Both wrong clients are found by their text.

**Transitions as GHC counts them** are the last number and what is made again, in all 36 cases. The four pairs of stores agree.

| Schedule | Last number | Again: never | Geometric | After each page |
| --- | ---: | ---: | ---: | ---: |
| 60 pages of one transition | 60 | 0 | 63 | 1,770 |
| Pages of 20 answers | 262 | 0 | 154 | 1,224 |
| An early answer, then 20 requests for nothing | 133 | 0 | 133 | 2,660 |

**Time and memory.** GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else running. List store. The compressed store shows the same pattern, and all samples are in [`agda/ca23a/recorded/`](../../agda/ca23a/recorded).

| Load | Client | Again | Median ms (range) | Live between pages, KB: most, mean | Peak, KB |
| --- | --- | ---: | ---: | ---: | ---: |
| 4,096 answers, 100 on a page | Never discards | 0 | 7 (6 to 10) | 963, 519 | 955 |
| | Geometric | 4,207 | 8 (8 to 10) | 963, 495 | 962 |
| | After each page | 246,280 | 53 (50 to 75) | 90, 69 | 979 |
| A gap of 2^15 transitions, 1,000 on a page | Never discards | 0 | 25 (20 to 29) | 5,041, 3,024 | 5,004 |
| | Geometric | 63,000 | 44 (42 to 55) | 5,041, 2,730 | 5,040 |
| | After each page | 528,000 | 282 (214 to 298) | 85, 67 | 4,991 |
| 2,000 pages of one transition | Never discards | 0 | 9 (8 to 10) | 383, 334 | 401 |
| | Geometric | 2,047 | 9 (8 to 11) | 383, 333 | 400 |
| | After each page | 1,999,000 | 441 (374 to 518) | 271, 158 | 382 |
| An answer after 2^15, then 100 requests for nothing | Never discards | 0 | 28 (23 to 34) | 5,069, 5,064 | 5,048 |
| | Geometric | 32,781 | 46 (36 to 56) | 5,051, 4,997 | 5,020 |
| | After each page | 3,278,100 | 1,605 (1,439 to 1,759) | 70, 65 | 5,049 |

The data between pages come from a driver of its own, with a major collection after each page. The peak comes from runs with frequent collections. The two can differ by some KB. In the row with 2,000 pages, what remains between pages is mostly the schedule itself.

## 6. Limits

- Finite trees and steps of one. The number doesn't say which tree, first limit or version it belongs to.
- The policies don't see time. Whether a wait is long only the caller knows.
- The bound counts transitions, not time or memory. A transition on a deep path costs the list more.
- The geometric client is measured on four loads. That it saves little memory is an observation, and no theorem.
- Pages are compared by answers, number and status. CA21C has the certified origins across stores.
- An abandoned replay isn't modelled here. CA23D (#822) limits that.

## 7. Recommendation

1. Keep the session by default, between pages and for requests that ask for nothing.
2. Before a long wait, discard it and keep the number, with the version of the counting rule. The next page then costs one replay.
3. If many waits may follow each other, discard only when the number has at least doubled since the last discard. All replays then cost at most twice the last number.
4. Add up the reported transitions. Never add quotas, and never add what a replay reports.
5. If the status alone is wanted, save it beside the number, and don't ask for it with an empty request.

No change of the shared session follows from this. When to discard remains the client's choice.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca23a/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base ebae456899639f7dd39a180768dd92b1036548c9`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca23a/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=ebae456899639f7dd39a180768dd92b1036548c9 agda/scripts/check.sh`

The last runs all eight parts, and CI runs the same parts on every head of the pull request.
