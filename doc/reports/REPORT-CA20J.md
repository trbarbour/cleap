# Report: step CA20J (the smallest checkpoint for an exact continuation)

26 December 2026 · Claude for Timothy Barbour · Brief [CA20J](../TASK-AGDA-CA20.md#ca20j) · Trace [`doc/trace/CA20J.md`](../trace/CA20J.md) · Base `790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54` · Sources [`agda/clients/CA20J/`](../../agda/clients/CA20J), [`agda/test/refused/CA20J/`](../../agda/test/refused/CA20J)

## 1. Answer

**One number is enough: the transitions spent, T.** For a fixed tree and first limit, one request for T answers within T transitions gives back every answer delivered and the exact session. All later replies are then the same. CA19J also stored the number of answers, and that isn't needed.

**It can't be left out either.** Whatever a client keeps, if the status of every later reply can be told from it, then so can T. So no checkpoint that fixes later replies tells histories apart less finely than T does.

**An arbitrary stored number can be checked for its range, and for nothing else.** The numbers from 0 to the length of the whole search each belong to a real history. `resume` refuses all others without extra work. It can't tell a number that belongs to another history, tree or first limit.

## 2. What is proved

For every finite tree, first limit and lists of requests from the public start `by-rounds`. `spent` is CA19J's specification of the transitions made. Names are in `CA20J.Checkpoint` and `CA20J.Remaining`.

| Statement | Name |
| --- | --- |
| A request for at least T answers within T transitions makes exactly those T, from any session | `to-the-last` |
| The replay of a history's number gives its answers and its session | `restored` |
| So every later list of requests gets the same replies and leaves the same session | `goes-on` |
| The same with demand T + 1, as the brief asks | `one-more` |
| A history delivers at most as many answers as it spent transitions | `delivered` |
| Every search is over after a certain number of transitions, and only one | `ends`, `Ends-once` |
| What a history spent and what is left after it add up to the whole search | `serve-ends` |
| If the later statuses of two histories agree, they spent the same | `same-spent` |
| For anything kept, of any type, from which later statuses can be told: equal things kept, equal numbers | `needed` |
| Every number up to the whole search is some history's, and no other is | `real`, `at-most-all` |
| `resume` gives a history's answers and session, and refuses each number that no history has | `resumed-history`, `refused-other` |

**Why demand T is enough.** The search can stop early only with T answers in hand. It makes at most one answer in each transition, so it has made all T by then.

**Why T is needed.** Sessions with different numbers have different amounts of search left. A request with a large enough quota says `exhausted` for one and `cut` for the other.

## 3. Smallest separating examples

The tree `deep` has the answers 2 and 1. They come after 3 and 8 of its 9 transitions, with the first limit 1.

| What is kept instead of T | What goes wrong | Name |
| --- | --- | --- |
| The number of answers | Spending 3 or 6 delivers one answer either way. The next request for 1 answer within 2 gives none or the 1 | `failures-count`, `failures-show` |
| The sum of the quotas, 100 for 3 spent | The replay runs to the end, past an answer that was never delivered. `resume` refuses it | `quotas-too-many` |
| The sum of the quotas, 4 for 3 spent | The replay is one transition too far, and **nothing refuses it** | `quotas-unnoticed` |

## 4. Controls

| Case asked for | Name | What it shows |
| --- | --- | --- |
| Empty history and zero work | `no-work`, `from-0` | The number is 0 for no request, demand 0 and quota 0 |
| Duplicate values | `sevens` | Two answers 7, at 5 and 7 transitions |
| Exhausted suffix | `after-the-last` | After the last answer one transition is left. Answers alone don't show it, and the status does |
| Unpaid failures | `failures-count`, `failures-show` | Failures after the last answer count |
| One step either side of an answer | `around-an-answer`, `one-further` | 2, 3 and 4 transitions, and how the next replies differ |
| Validation | `the-last-one` | 9 is accepted for `deep`, and 10 refused |
| Query identity | `another-query` | 3 is accepted for two trees and two first limits, with other answers |

**Three refused files, each with an accepted twin:** `Quotas` (the quotas in place of the number), `CountOnly` (two histories with one answer each taken for one checkpoint) and `OtherLimit` (a checkpoint for one first limit used with another).

## 5. What must go with the number

- **The query:** the program with its arguments, and the version of what generates its tree. Another tree accepts the number too.
- **The first limit.**
- **The transition rule of the search.** A change in what counts as one transition changes the meaning of every stored number. CA20K asks the same between the two stores.

Inside Agda the tree and the first limit are indices of the type, so a mix-up is refused. Once written down, the caller has to keep them.

## 6. Limits

- Finite trees, steps of one, and the runtime's list as store.
- `needed` is about clients that see the status. After the last answer, a client that reads only answers needs less.
- It says that T can be told from whatever is kept. It is no bound on the bytes of a stored number.
- `spent` is a specification. The shared session doesn't report it, and CA20I studies that.
- `all-of-it` is a specification too. To compute it one runs the search to its end. `resume` doesn't need it.
- Nothing was compiled or timed.

## 7. Recommendation

1. Store the first limit, the transitions spent and the identity of the query. The number of answers may be stored as a check, since the replay returns it.
2. Never derive the number from quotas.
3. Use `resume` for a number that comes from outside. It makes the same transitions as the replay.
4. Count transitions where they are made, as CA20I plans. Without that a client has to keep its requests.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca20j/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54`
- `CLEAP_AGDA_BASE=790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54 agda/scripts/check.sh`

The third runs all eight parts, and CI runs the same parts on every head of the pull request. The planning round's probe had the bound on answers and the replay with demand T + 1, and I started from it.
