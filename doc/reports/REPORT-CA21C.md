# Report: step CA21C (one number, counted by either store and replayed on either)

26 December 2026 · Claude for Timothy Barbour · Brief [CA21C](../TASK-AGDA-CA21.md#ca21c) · Trace [`doc/trace/CA21C.md`](../trace/CA21C.md) · Base `c48309a1e6ad5744a1ea54d5d133a3edde6903cf` · Sources [`agda/clients/CA21C/`](../../agda/clients/CA21C), [`agda/test/refused/CA21C/`](../../agda/test/refused/CA21C)

## 1. Answer

**CA20J's one number works between the two stores, in all four directions.** The store that served the history counts its transitions T by its own steps. Either store replays one request for T answers within T transitions. The replay gives back exactly what was delivered, and every later reply has the answers and the status that the history itself would get. Answers at equal places from the beginning of the search have equal certified origins.

**The condition on the counting rule is exact.** For readers with the replies of the search by rounds, a rule can be used if and only if, for every history, its number is

- the number of transitions spent, or
- any number that is at least the whole search, if the history has reached the end.

So a change in what is charged makes stored numbers wrong wherever it changes a number before the end of the search.

## 2. What is proved

For every finite tree, first limit and lists of requests from the public start. A *reader* is CA20K's: abstract states, a beginning, replies and a status. A *rule* gives the number that is stored after some requests. *Portable* from R to R′ means that every later reply of R′, after the replay of R's number, is the one that R would give after the history.

| Statement | Name |
| --- | --- |
| Portable, if R and R′ give the same replies from the beginning and the number brings R itself back | `Compatible.portable` |
| Conversely both follow, if the empty history is counted as 0 and R′ does nothing with quota 0 | `alike`, `counted` |
| A rule brings the search by rounds back exactly if it is `Right`, as in section 1 | `right-counts`, `counts-right` |
| The same between any two readers with its replies | `right-ports`, `ports-right` |
| Between the stores, in either direction or to the same store, with the source's own count | `Either.either-way` |
| The replay's one reply has everything delivered, and the status | `same-page`, `replay-reply` |
| Equal origins at equal places, on the replay page and on all later pages | `origins-replayed`, `origins-after` |
| Both later pages begin at the same place, so equal places on them are enough | `from-page` |
| Both stores do nothing with quota 0 | `idle` |

No statement compares the states of the two stores.

**How it is proved.** `either-way` was tried by the planning round and is a few lines from CA20J and CA20K. New are the two converses. They use CA20J's result that later statuses determine the number spent, and that every number up to the whole search is the number of some history.

## 3. Smallest separating example

The tree `pairs` has the answers 7 and 7, after 5 and 7 of its 8 transitions, with the first limit 1. One answer has been delivered.

| Number stored | Replayed on | The next two answers | Name |
| --- | --- | --- | --- |
| 5, the transitions spent | Either store | 7 | `seven-and-seven` |
| 4, if the beginning of a round isn't charged | The list | 7, 7: the first was already delivered | `too-few`, `again-seven` |
| 100, the quota | The list | None: the second 7 is lost | `quotas-before` |
| 5 | CA17B's search, which charges more | 7, 7: the first was already delivered | `old-and-new` |
| 7, that search's own number | CA17B's search | 7 | `old-and-new` |

## 4. Controls

| Case asked for | Name | What it shows |
| --- | --- | --- |
| T = 0 | `from-nothing` | No request, demand 0 and quota 0 give 0, and the other store begins at the beginning |
| No answers yet | `no-answers-yet` | After 2 transitions the replay gives nothing, and one more transition gives the first answer |
| Equal values across pages | `seven-and-seven`, `one-origin`, `two-origins` | The second 7 comes once. In `draws` the value (2, 0) stands before and after the replay, with two origins, and the later one is the history's own |
| Exhaustion | `at-the-end`, `quotas-there` | The number is 8. A larger one does no harm here |
| Changed charging | `one-round`, `too-few`, `not-right`, `not-portable` | A search with one round doesn't show the difference |

**Three refused files, each with an accepted twin:** `FreeRounds` (the rule without a charge for a new round, offered with the proof for the right one), `OldNumber` (CA17B's search with the present search's number) and `OtherPage` (an answer after the replay taken for an equal one before it).

## 5. What this means for a stored number

- It can move between the two stores without conversion.
- Beside it belong the query, the first limit and a version of the charging rule. A new version is needed as soon as one history gets another number before its end.
- A change that keeps all replies to all quotas keeps the numbers valid.
- A test that has only one round, or only finished searches, can't detect a wrong rule.

## 6. Limits

- Finite trees, and steps of one.
- The exact condition is about clients that read the status. After the last answer, a client that reads only answers needs less.
- For CA17B's search its own number is shown to work in one case, not in general.
- `spent-in` is a specification. Neither shared session reports it, and CA21A studies that.
- The number is trusted here. A number from outside is CA21D's.
- Nothing was compiled or timed.

## 7. Recommendation

1. Use the one number for both stores, with the version of the charging rule beside it.
2. Judge a new store or reader by `Faithful` alone: the same replies to all requests from the beginning, with small quotas.
3. Judge a new counter by `Right` alone, which mentions no store.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca21c/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base c48309a1e6ad5744a1ea54d5d133a3edde6903cf`
- `CLEAP_AGDA_BASE=c48309a1e6ad5744a1ea54d5d133a3edde6903cf agda/scripts/check.sh`

The third runs all eight parts, and CI runs the same parts on every head of the pull request.
