# Report: step CA24A (keep a ready session when the credit doesn't cover a move)

26 December 2026 · Claude for Timothy Barbour · Brief CA24A in `doc/TASK-AGDA-CA24.md` (#866) · Trace [`doc/trace/CA24A.md`](../trace/CA24A.md) · Base `01be3ec847ba15075c2f918e327ed5881e20bc81` · Sources [`agda/clients/CA24A/`](../../agda/clients/CA24A), [`agda/test/refused/CA24A/`](../../agda/test/refused/CA24A), [`agda/ca24a/`](../../agda/ca24a)

## 1. Answer

**One comparison before a move is enough to keep a good session.** CA23D's client has one credit for all replays. If it is ready and moves to another store with a credit below its number, it never shows a page again. The guard here compares the two first and declines such a move. Nothing is given up, nothing is charged, and the next page is the one that would have come anyway.

**The guard is exact for a ready session.** Every move that it declines would have been the end of that client, whatever followed. Every move that it allows comes back to the number, if the caller then allows enough transitions.

**The rule of the brief has a gap, and a second rule closes it.** The brief protects only a ready session. A second move during the replay can still waste the credit and lose the client. The rule `while-able` also declines a move from a replay that the credit still covers. Then a client that can come to its number never loses that, for any events. I recommend this rule.

## 2. The two rules

T is the present number, C the credit that is left, and m the number of transitions still missing.

| State of the client | `when-ready` declines a move if | `while-able` declines a move if |
| --- | --- | --- |
| Ready | C < T | C < T |
| Replaying | never | C < T and m ≤ C |
| Refused | never | never |

A replay that the credit doesn't cover has nothing to lose, so its moves are allowed. All other events are CA23D's own.

`declined T C` is a verdict of its own. It says that the credit doesn't cover the number. Only `no-such-number` says that the search doesn't have it.

## 3. What is proved

For every finite tree, first limit, store and list of events, and for both rules unless noted. N is the length of the whole search.

| Statement | Name in `CA24A.Right` |
| --- | --- |
| The guarded client is CA23D's client on the events without the declined moves: the same client afterwards, the same shown, the same charges | `as-accepted`, `seen-as`, `charged-as` |
| All charges and the credit left add up to the credit given, so all replays cost at most that | `accounts`, `never-more` |
| All pages are those of one search on the list that never stopped | `one-search` |
| A number up to N is never refused | `never-refused` |
| A declined move costs nothing and leaves all later observations as they were, the next page included | `no-change`, `next-page` |
| A ready session's move is declined if C < T, and made if T ≤ C | `when-declined`, `when-moved` |
| If a ready session's move is declined, CA23D's client would have gone on replaying for ever after it | `would-be-lost` |
| If it is made, calls for T transitions come back to T, and cost just T | `comes-back` |
| `while-able`: a credit that covers what is missing still does after any events | `still-able` |
| `while-able`: from C ≥ T, calls for what is missing end in a verdict after any events. For a number of the search it isn't a refusal | `decides`, `never-refused` |

During a replay, `while-able` may decline a move that would have led to a verdict, namely if the number is too large and the credit covers the search but not the number. The replay under way then gives that verdict, for less.

## 4. The cases of the brief

Computed by Agda for all four pairs of stores (`CA24A.Controls`), two of them with a move to the same store. `pairs` has 8 transitions, with an answer after 5 and 7.

| Case | Number, credit | What happens |
| --- | --- | --- |
| Exact credit | 5, 10 | The move is made, and comes back with nothing left. A second one is declined, and the page is there |
| One short | 5, 9 | The first move is declined, and the page is there. CA23D's client ends out of credit, one transition short |
| Same store again and again | 5, 20 | Three moves are made for 5 each. All later ones are declined |
| A new page raises the number | 5, 11 | The credit left is 6. The move is made before the page. After it the number is 7, and the move is declined |
| The overrun of nine steps | 10, 12 | `when-ready`: 8, a move, 4, out of credit, and no verdict. `while-able`: 8, declined, 1, no such number |
| Its neighbour | 9, 12 | `while-able`: 8, declined, 1, there |
| A second move during the replay | 5, 13 | `when-ready` loses the client. `while-able` keeps it |

A move to the same store costs as much as any other, and is of no use to a ready client. The guard doesn't forbid it.

## 5. Checks that must fail

- `SessionLost`: a guard that begins again first and compares then. It says `declined`, but the page is gone.
- `StaleNumber`: a guard that compares with the number given at first. After a page it allows a move that it should decline.
- `DeclinedIsInvalid`: a declined move, taken for a refusal of the number.

Each has an accepted twin in the same file.

## 6. The compiled program

`run.py check` compares it with a model in Python: one list of transitions and three numbers, with no store and no session. 3,273 runs print what the model expects. Each of the six verdicts occurs in at least 336 of them. No proof is compiled in.

**Transitions as GHC counts them**, openings of rounds included. The four pairs of stores give the same figures. For each rule: replayed, and new for pages. The last column is CA23D's client.

| What is done | Credit | `while-able` | `when-ready` | No guard |
| --- | ---: | --- | --- | --- |
| Overrun: 8, a move, the rest | 12 | 9, 0, refused | 12, 0, lost | 12, 0, lost |
| Exact credit, a second move, a page | 200 | 200, 54, page | 200, 54, page | 200, 0, lost |
| One short, a page | 199 | 100, 54, page | 100, 54, page | 199, 0, lost |
| Four moves to the same store, a page | 350 | 300, 54, page | 300, 54, page | 350, 0, lost |
| A page, a move, a page | 220 | 100, 74, two pages | 100, 74, two pages | 220, 54, one page |
| A move, another during its replay, a page | 250 | 200, 54, page | 250, 0, lost | 250, 0, lost |

The sums are what GHC counted, exactly. So a declined move makes no transition, and no request is run twice.

**Time.** 65,535 equal answers were read, and the number is 131,070. The credit is 2.5 times that. The caller moves twice and asks for a page. GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else running. Live data is the most that a collector sees when it runs after every 256 KB.

| Stores | Guard | Median ms (range) | Allocated MB | Live MB | Ends with |
| --- | --- | ---: | ---: | ---: | --- |
| List | `while-able` | 59 (51 to 68) | 107 | 1.6 | page |
| List | `when-ready` | 56 (52 to 68) | 107 | 1.6 | page |
| List | none | 66 (62 to 76) | 134 | 1.6 | out of credit |
| Compressed | `while-able` | 50 (40 to 51) | 154 | 1.6 | page |
| Compressed | `when-ready` | 51 (42 to 60) | 154 | 1.6 | page |
| Compressed | none | 56 (46 to 63) | 193 | 1.6 | out of credit |

The guard saves the replay that it declines, and its own cost can't be seen. With 10,000 further moves all three clients take about 300 ms. I take that to be the cost of reading and printing 10,000 events, since the client without a guard has it too. All samples are in [`agda/ca24a/recorded/`](../../agda/ca24a/recorded).

## 7. Limits

- The guard compares numbers. It can't know if the caller will allow enough transitions afterwards.
- With `while-able`, a caller that finds a store too slow can't leave it when the credit covers only the present replay. That is the price of never being lost.
- A client that begins with a credit below its number is not helped. It may never decide, as CA23D proves.
- A forced loss of the session, such as a restart of the machine, isn't a move that can be declined.
- The credit is transitions, not time or memory. Finite trees and steps of one.
- The proofs are about the Agda functions. That the compiled program does just this work is a test.

## 8. Recommendation

1. A client with a limit on replay should compare its credit with its present number before it gives up a session, by the rule `while-able`.
2. It should tell the user "not enough credit to move" and go on, and keep that apart from "no such number".

No change of the shared session is proposed. A limit there would be Tim's decision, as REPORT-CA23D says.

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca24a/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 01be3ec847ba15075c2f918e327ed5881e20bc81`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca24a/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=01be3ec847ba15075c2f918e327ed5881e20bc81 agda/scripts/check.sh`

The last runs all eight parts, and CI runs the same parts on every head of the pull request.
