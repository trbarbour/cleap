# Report: step CA23D (one limit on replay, however often a client begins again)

26 December 2026 · Claude for Timothy Barbour · Brief CA23D in `doc/TASK-AGDA-CA23.md` (#813) · Trace [`doc/trace/CA23D.md`](../trace/CA23D.md) · Base `ebae456899639f7dd39a180768dd92b1036548c9` · Sources [`agda/clients/CA23D/`](../../agda/clients/CA23D), [`agda/test/refused/CA23D/`](../../agda/test/refused/CA23D), [`agda/ca23d/`](../../agda/ca23d)

## 1. Answer

**One credit bounds all replays together.** A client that goes back to a stored number replays that many transitions. If it abandons the replay and begins again, on the other store or on the same, it pays again. Here the credit belongs to the client and not to the session, so a move doesn't renew it. For every tree, store, number and list of events, all replays together cost no more than the credit. Abandoned ones are included.

**Running out of credit says nothing about the number.** The client shows `suspended` if it can go on, `out-of-credit` if it can't, and `no-such-number` only if a replay came to the end of the search before the number. So no number that the search has is ever refused.

**The credit decides if one replay fits into it.** A replay without a move ends with the number reached, or with a refusal, if the credit covers what is missing or what is left of the search. With less, no order of events ever decides.

**This corrects a sentence in REPORT-CA22M** (#799), section 1. It says that a number that is too large is refused "after at most as many transitions as the search has". That holds only without a move during the check. With two moves the search of nine transitions below takes 25, and with more moves there is no bound. CA22M's theorems are right, and no page is ever shown for such a number.

## 2. The client

| Event | What it does | Charge |
| --- | --- | --- |
| `work w` | Goes on with the replay, for at most w transitions, the credit, and what is missing | The transitions that the store's search reports |
| `page r` | The next page, once the number is reached | None. New transitions are added to the number |
| `move-to h` | Abandons what it has. Begins again on the store h | None, until the next `work` |

A page is new work and not replay, so the credit doesn't limit it. The caller gives each page a quota.

## 3. What is proved

For every finite tree, first limit, store, number T, credit C and list of events. N is the length of the whole search. The client never computes it.

| Statement | Name in `CA23D.Within` |
| --- | --- |
| All charges and the credit that is left add up to C. So all replays cost at most C | `accounts`, `never-more` |
| A charge is what CA21A's request reports, and at most the allowance | `is-charged`, `within-allowance` |
| Beside a refusal stands a session that made all N transitions and is over, and T is larger than N | `refusal`, `refused-means` |
| A number up to N is never refused | `never-refused` |
| All pages, over all moves, are those of one search on the list that began at T and never stopped | `one-search` |
| If either store counted T for a history (CA21C), they are the pages that follow this history | `after-history` |
| T is at most N, m transitions are missing, and the credit and the allowances that follow without a move are at least m: the number is reached, for just m | `comes-there` |
| T is larger, and L transitions of the search are left: the same with L, and the number is refused | `finds-out` |
| With a credit below both T and N, the client is still replaying after any events | `undecided` |

`comes-there` and `finds-out` start from any replay under way, whatever was abandoned before. `undecided` shows that their condition on the credit can't be weakened.

## 4. The example of the brief

CA21B's tree `deep` has nine transitions with the first limit 1. The number is 10, one too many.

| Event | Credit 25 | Charge | Credit 12 | Charge |
| --- | --- | ---: | --- | ---: |
| `work 8` | suspended, 2 missing | 8 | suspended, 2 missing | 8 |
| move | suspended, 10 | 0 | suspended, 10 | 0 |
| `work 8` | suspended, 2 | 8 | out of credit, 6 | 4 |
| move | suspended, 10 | 0 | out of credit, 10 | 0 |
| `work 8` | suspended, 2 | 8 | out of credit, 10 | 0 |
| `work 1` | no such number | 1 | | |

Agda computes both for all four pairs of stores, two of them with a move to the same store (`eight-and-move`, `twelve`). Without a move a credit of nine is enough (`just-enough`). With eight, the numbers 9 and 10 look alike but for what is missing, although the search has the first.

**A credit that is given back at each move bounds nothing.** `CA23D.Compared` has that client. Eight transitions and a move, n times, cost 8n for every n (`forever`), though each session keeps to its credit of 12. The right client stays within 12 (`stops`).

## 5. Checks that must fail

- `CreditReset`: the client above, offered with the total of the right one. Refused: `16 != 12`.
- `CreditIsVerdict`: out of credit, taken for a refusal of the number. Refused: `out-of-credit 2 != no-such-number`.

Each has an accepted twin in the same file.

## 6. The compiled program

`run.py check` compares it with a model in Python: one list of transitions and three numbers, with no store and no session. 1,649 runs print what the model expects. All five verdicts occur in at least 300 of them. No proof is compiled in.

**Transitions as GHC counts them**, openings of rounds included. The four pairs of stores give the same figures.

| What is done | Credit | Charged | New, for pages | Counted by GHC |
| --- | ---: | ---: | ---: | ---: |
| The example above | 25 | 25 | 0 | 25 |
| The same | 12 | 12 | 0 | 12 |
| The same, credit given back at a move | 12 | 25 | 0 | 25 |
| Ten replays of 100, each abandoned. 262 transitions in all | 1,000 | 1,000 | 0 | 1,000 |
| The same | 300 | 300 | 0 | 300 |
| The same, credit given back at a move | 300 | 1,262 | 0 | 1,262 |
| A move after each of four pages | 1,000 | 510 | 210 | 720 |
| The same | 300 | 300 | 170 | 470 |

**Time.** 65,535 equal answers were read, and the number is 131,070. The caller abandons ten replays shortly before their end, and lets the last one finish. GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else running.

| Credit | List only, median ms (range) | Compressed only | Allocated MB, list | Ends with |
| --- | ---: | ---: | ---: | --- |
| The number | 30 (28 to 38) | 22 (21 to 24) | 54 | out of credit |
| Twice the number | 52 (51 to 66) | 38 (37 to 40) | 107 | out of credit |
| Five times | 121 (119 to 134) | 86 (85 to 90) | 268 | out of credit |
| 10^30 | 256 (250 to 264) | 183 (180 to 185) | 584 | reached |

The time follows the transitions charged. Live data wasn't measured. All samples are in [`agda/ca23d/recorded/`](../../agda/ca23d/recorded).

## 7. Limits

- **A move can spoil a good session.** A client that is ready and moves with a credit below its number never gets there again (last rows of `Controls.paging`). It is told so only after the replay. The caller can compare the two numbers before a move.
- The credit is fixed at the start. A client that adds credit later would be bounded by the sum of what it was given. That isn't modelled.
- Each new client has a new credit. A service that accepts numbers from many callers needs a limit across clients too.
- The charge is transitions, not time or memory. One transition on a deep path costs the list more.
- Finite trees and steps of one. The number doesn't say which tree, first limit or version it belongs to.
- Charges are proved to be the numbers that the requests report, and CA21A proves these right in its model of the search. That the compiled program does just this work is a test, and no proof.

## 8. Recommendation

1. Use one credit for each stored number that comes from outside, and never renew it at a move.
2. Choose at least the number itself if it is trusted. For one that isn't, choose what a refusal is worth to the caller. An answer isn't certain below the smaller of the number and the search.
3. Keep `out-of-credit` apart from `no-such-number` in any message to a user.
4. Don't move a ready client unless its credit covers its number.

A limit on replay in the shared session (`CA11J.RoundsCounted`, #812) would be Tim's decision. I don't propose one now: `resume-at` is for the client's own numbers.

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca23d/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base ebae456899639f7dd39a180768dd92b1036548c9`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca23d/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=ebae456899639f7dd39a180768dd92b1036548c9 agda/scripts/check.sh`

The last runs all eight parts, and CI runs the same parts on every head of the pull request.
