# Report: step CA25J (little memory and safe moves in one client)

26 December 2026 · Claude for Timothy Barbour · Brief CA25J in `doc/TASK-AGDA-CA25.md` (PR 927) · Trace [`doc/trace/CA25J.md`](../trace/CA25J.md) · Base `a5558f9c4fc1f028983c2952829f9404ea8a0f84` · Sources [`agda/clients/CA25J/`](../../agda/clients/CA25J), [`agda/ca25j/`](../../agda/ca25j), [`agda/test/refused/CA25J/`](../../agda/test/refused/CA25J)

## 1. Answer

**Yes.** One client of a stored search can have both: it keeps no old answer while it validates its number (CA24B), and it declines a move that would lose it (CA24A's rule `while-able`). After every event it is CA24A's client, which uses counted requests: the same reply, charge, credit left, missing number and session. This is proved for every tree, first limit, store, number, credit and list of events.

**CA24B's check can't be put in as it stands.** When the search ends before the number, that check says only that it failed. A client that pays for its transitions must know how many were made. The walk here therefore gives back what it didn't spend. That needs no extra counter.

**A move can't refresh the credit.** Whatever the events, all charges together are at most the credit given at the beginning.

**The gain is in large calls.** With 65,535 different answers in one call the most live data is 0.04 MB, and with counted requests 6.3 MB. Between two calls both keep the same. A wide frontier costs both the same.

## 2. How it works

`Frugal.walk h n x` makes n transitions of a session and drops each answer when it comes to it. It gives the session (`came`), or, if the search was over too early, the part of n that is left (`ran-out`). `frugal` uses it for work on a replay. For all other events it is CA23D's `step`: a page needs its answers, and a move makes no transition. `safely` puts CA24A's test before each event.

## 3. What is proved

In `CA25J.Right`:

| Statement | Name |
| --- | --- |
| For *any* session of either store, the walk is the counted request for n answers within n, without its answers. If it ran out, what is left and what the request made add up to n | `walk-is` |
| CA24B's walk is this one with the count forgotten | `forgotten` |
| One event: the same outcome as CA23D's step, and as CA24A's guarded client | `same-step`, `same-event` |
| Any events: the same client (number, credit, missing, session), the same things seen with their charges, and the same total | `same-client`, `same-seen`, `same-charges` |
| What was charged and what is left add up to the credit given; so all charges are at most that credit, through any moves | `accounts`, `never-more` |
| All pages are those of one search that began at the number and never stopped | `one-search` |
| A credit that covers the replay always will, and enough calls then come to a verdict | `still-able`, `decides` |

The last three rows are CA24A's theorems, carried over by the equations.

## 4. Controls

Small searches, with everything seen and charged written by hand, each by computing for all four pairs of stores (`Controls`):

| Case | What is seen |
| --- | --- |
| Validation interrupted three times, once by a request for a page and once by work of zero | 2, 2 and 1 transitions are charged; then the page |
| Exact credit for one move, and a second move | The first replay is paid in full; the second move is declined with credit 0, and the page is still there |
| One short | The first move is declined with credit 4 of 5; the page is still there |
| A second move during a replay | Declined, and the replay goes on |
| Work of zero, credit zero, number zero | No charge |
| Overrun by one, and its neighbour | 9 transitions for the number 10: only the one that was made is charged, and the number is refused. The number 9 is accepted |

**Two clients are wrong on purpose.** `by-the-grant` uses CA24B's walk alone and charges all that it was granted: 2 for one transition. `refreshing` gives the credit back at a move: a credit of 9 pays for 15 transitions. Both are detected by computing, and a refused file stands for each. A third refused file tries to keep answers in the result of a walk.

## 5. Compiled

`run.py check`, against CA24A's model in Python, which has one list of transitions and three numbers:

- **Replies.** 1,968 requests to this client and to CA24A's, for four pairs of stores and six credits, printed what the model expects, and so did 9 written by hand. 555 of the requests tell the first wrong client, and 688 the second.
- **Work.** For six histories and all pairs of stores GHC counted the same transitions by each store's machine as for CA24A's client.
- **Memory.** One call for a replay that passes 65,535 answers needs less than 1 MB here, and more with CA24A's client.
- No proof is compiled into the client.

`run.py measure`: the replay, a move, the replay again, a move that is declined, and a page. So each run makes two replays, in 1, 10 or 1,000 calls each. Seven interleaved rounds after a warm-up, one process a run, normal optimisation, nothing else running. Median milliseconds with the least and the most. They include the start of the process, which is 3.7 (3.3 to 3.9) for a request that is refused. The most live data comes from a run of its own with frequent collections. The live data at a pause is weighed after a full collection.

| Load | Stores | Calls | Client | ms | Allocated MB | Most live MB | At a pause |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 65,535 different answers, depth first | list | 1 | this | 213 (205 to 285) | 83.0 | 0.04 | 0.08 |
| | | | CA24A | 264 (239 to 346) | 153.2 | 6.29 | 0.08 |
| | compressed | 1 | this | 100 (94 to 131) | 322.1 | 0.04 | 0.08 |
| | | | CA24A | 141 (121 to 206) | 389.2 | 6.30 | 0.08 |
| | list, then compressed | 1 | this | 145 (126 to 170) | 202.5 | 0.04 | 0.08 |
| | | | CA24A | 267 (190 to 278) | 271.2 | 6.31 | 0.08 |
| | compressed | 1000 | this | 105 (80 to 126) | 331.6 | 0.33 | 0.35 |
| | | | CA24A | 122 (93 to 144) | 398.8 | 0.34 | 0.35 |
| A wide frontier, no answer yet | list | 1 | this | 99 (85 to 132) | 51.0 | 14.27 | 14.73 |
| | | | CA24A | 109 (93 to 122) | 74.0 | 14.44 | 14.73 |
| | compressed | 1 | this | 147 (133 to 161) | 99.2 | 18.33 | 19.17 |
| | | | CA24A | 178 (153 to 185) | 122.3 | 18.88 | 19.17 |

All 72 rows and the raw times are in [`recorded/`](../../agda/ca25j/recorded). The 0.35 MB of the runs with 1,000 calls are mostly the 2,000 events of the input. In the last two loads the weight at a pause is a little above the "most live" of the other run, because collections come at different places. Many of the times overlap. Allocation hardly varies, and is less here in every row.

## 6. Limits

- The theorems are about transitions, requests and sessions. Memory and time are measured, for four loads.
- The equations hold for work given in calls of any size. That *one* transition is not interrupted is part of the model.
- The client trusts its caller to give the credit once. A caller that begins a new client gives a new credit.
- It doesn't check whose history a number comes from (CA22B).

## 7. Recommendation

1. **Where one call may be large, use this client in place of CA24A's.** `same-seen` and `same-client` say that nothing else would change.
2. **With small calls there is no reason to change.** The memory is the same.
3. A checker of stored numbers that anybody pays for should report what it didn't spend. That is a small change to CA24B's result type, and isn't made there.

Whether the client of the stored format gets a credit at all is a decision about a public interface, and not made here.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca25j/run.py check'`, and `measure DIRECTORY`
- `agda/caf2/run.sh roots $(cat agda/ca25j/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base a5558f9c4fc1f028983c2952829f9404ea8a0f84`
- `CLEAP_AGDA_BASE=a5558f9c4fc1f028983c2952829f9404ea8a0f84 agda/scripts/check.sh` (its parts ran in CI only)

Trusted are Agda with its machine arithmetic, and for the measurements its compiler, GHC and the driver's four postulates.
