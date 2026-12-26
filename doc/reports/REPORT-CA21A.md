# Report: step CA21A (the compressed store says how much work a request did)

26 December 2026 · Claude for Timothy Barbour · Brief: CA21A in `doc/TASK-AGDA-CA21.md` (PR 724) · Trace [`doc/trace/CA21A.md`](../trace/CA21A.md) · Base `c48309a1e6ad5744a1ea54d5d133a3edde6903cf` · Sources [`agda/clients/CA21A/`](../../agda/clients/CA21A), [`agda/test/refused/CA21A/`](../../agda/test/refused/CA21A), [`agda/ca21a/`](../../agda/ca21a)

## 1. Answer

**A request on the compressed store can report its transitions from the run that answers it, as CA20I's does on the list.** The answers and the session are those of CA11J's `moreᶜ`, and the number is CA20K's `used-in`. Both are proved for every request and session.

**It makes no extra pass over the compressed decisions.** GHC counted the same transitions, the same steps of lookups and the same steps of updates with the number and without it.

**Both stores report the same numbers** for the same requests from the beginning. So a checkpoint noted with one store can be replayed on the other.

**One trap was found on the way.** A plain function around the opaque request ran the list's search three times. Section 5 has it.

## 2. What is proved

For every type of answers, tree, session, request and list of requests, with limits raised by one. `h` is either store. Names are in `CA21A.Exact`.

| Statement | Name |
| --- | --- |
| Without its number, a counted reply is the reply of `more-in h` | `same-reply-in` |
| Its number is CA20K's `used-in h` | `same-count-in` |
| Both for a list of requests: the replies are those of `serve-in`, and the total is `spent-in` | `same-replies-in`, `same-total-in` |
| The total of a history and a later one is the sum of the two, where the later one begins with the session that was left | `adds-up-in` |
| From the beginning, the total with either store is CA19J's `spent` | `same-numbers` |
| After one history on both stores, the next request reports the same number on both | `same-next` |
| The checkpoint noted from the replies of either store is CA19J's | `noted-in-is` |

The last three are about searches that begin with `by-rounds-in`. The definitions used are CA17D's `ask`, CA11J's `moreᶜ`, `more-in` and `serve-in`, CA20K's `countᶜ`, `used-in`, `spent-in` and `one-checkpoint`, and CA20I's `more-counted`, `same-reply` and `same-count`.

**The method is CA20I's.** The search carries what is left of its quota. `ask-countedᶜ` is CA17D's `ask`, clause by clause, and returns that rest. The number is the quota without it.

## 3. Smallest separating example

The tree `deep` has the answers 2 and 1. The first limit is 1. A client asks for 1 answer within 100, and then for 1 answer within 3.

| | Transitions reported | Quotas |
| --- | --- | --- |
| First request: the answer 2 | 3 | 100 |
| Second request: no answer | 3 | 3 |
| Together | 6 | 103 |

The compressed store reports 6. Replayed on the list, a checkpoint with 6 gives back the answer 2. One with 103 gives 2 and 1, and the client never got the 1. These are `by-count`, `restored-on-list` and `by-quotas`.

## 4. Controls

In `CA21A.Controls`, on the compressed store, with every number written by hand.

| Case | Name | Result |
| --- | --- | --- |
| Quota 0, or 0 answers wanted | `zero-quotaᶜ`, `zero-demandᶜ` | 0 transitions, for every session |
| An early answer | `early` | 3 of 100. `WholeQuota`, which claims 100, is refused |
| A round opens again | `only-failures`, `just-opened`, `both-sides` | The opening is one transition. `OneShort`, which takes it for free, is refused |
| Only failures are left | `failing-suffix`, `no-more` | 1 transition without an answer, and then 0 |
| A key that is met again | `met-again`, `met-again-0` | 5 transitions on both stores. The second look costs one, and no price |
| Two equal answers | `equal-values` | 5 transitions, and then 2 |

## 5. The compiled program

[`agda/ca21a/run.py`](../../agda/ca21a/run.py) `check` passed:

- **Outputs:** 5,254 runs of nine clients, with both stores, printed the answers and numbers that a separate model in Python expects. The model knows of no store.
- **Generated trees:** in 396 runs both stores printed one text, with the answers of `more-in`.
- **No proof** is compiled into the client.

**What GHC counted**, without its optimiser. The first tree has 2,047 nodes up to its only answer. The second is a complete tree of height 10 whose paths meet their first choice again, with 3,071 nodes. Each opens 10 rounds besides, so 2,057 and 3,081 are reported.

| Tree | Client, compressed store | Transitions | Steps of lookups | Steps of updates |
| --- | --- | --- | --- | --- |
| First | `more-in`, without a number | 2,047 | 7,574 | 4,856 |
| | Counted, whichever parts are printed | 2,047 | 7,574 | 4,856 |
| | Wrong: a second walk for the number | 4,094 | 15,148 | 9,712 |
| | Wrong: the reply named in a `let` | 6,141 | 22,722 | 14,568 |
| | Wrong: not opaque | 8,187 | 30,296 | 19,424 |
| Second | `more-in`, without a number | 3,071 | 10,241 | 9,218 |
| | Counted, whichever parts are printed | 3,071 | 10,241 | 9,218 |
| | Wrong: a second walk for the number | 6,142 | 20,482 | 18,436 |

The first tree in three requests within 700 gave the first two rows again. The list has the same transitions. The wrong clients print the same text as the right one.

**The trap.** `from-list` puts CA20I's reply into the record that both stores share. While it was a plain function, the list's client ran the search three times, 6,141 transitions for 2,047, although `more-counted` inside is opaque. Agda unfolds the plain function in a client's `with`, and each of the three parts then has a call of its own. Opaque, it runs once. The client `u` with the list keeps the mistake as a control. **So whoever wraps such a request in a record of their own must make the wrapper opaque too.**

**Cost.** Seven rounds after a warm-up, clients and stores interleaved, a new process each time. The time is that of the whole process.

| Load | Store | Client | Median ms (least to most) | Bytes for each transition | Most live MB |
| --- | --- | --- | --- | --- | --- |
| The only answer after 2^19 nodes, one request | List | No number | 394 (386 to 408) | 472 | 78.2 |
| | | Counted | 442 (437 to 458) | 496 | 78.3 |
| | Compressed | No number | 575 (563 to 600) | 863 | 123.5 |
| | | Counted | 579 (572 to 600) | 887 | 124.5 |
| | | Second walk | 1,113 (1,091 to 1,137) | 1,597 | 212.4 |
| The same, 525 requests within 1,000 | List | No number | 456 (445 to 461) | 474 | 79.4 |
| | | Counted | 439 (429 to 450) | 501 | 78.6 |
| | Compressed | No number | 584 (576 to 593) | 865 | 124.0 |
| | | Counted | 582 (565 to 598) | 891 | 123.5 |
| | | Second walk | 727 (710 to 746) | 1,306 | 123.6 |
| 1,024 paths of 210 choices, all answers | List | No number | 198 (197 to 252) | 1,952 | 0.27 |
| | | Counted | 199 (198 to 202) | 1,974 | 0.27 |
| | Compressed | No number | 21 (20 to 22) | 10,042 | 4.46 |
| | | Counted | 19 (18 to 21) | 10,064 | 4.46 |
| | | Second walk | 30 (30 to 32) | 18,433 | 4.59 |

With the compressed store the number costs 22 to 26 bytes for each transition, and no time that shows. With the list, one large request was 12 % slower here, 442 ms against 394, and the same work in small requests wasn't.

[`recorded/`](../../agda/ca21a/recorded) has the raw data. Allocation and live data are GHC's own figures. Live data come from separate runs with frequent collections, `-G1 -A256k -F0.1`. Built by the pinned Agda with GHC's flags `-rtsopts`, and for the counts also `-O0 -prof -fprof-auto-top`. The helper stops a run at its limits of time and memory, and none was stopped.

## 6. Limits

- Finite trees, steps of one, and CA11J's two stores. The plain trie isn't offered there.
- The number is work in transitions, not time. A transition can take many steps in the compressed store, and an opening counts as one however much waits.
- `opaque` doesn't protect a client that names the reply in a `let`.
- That the compiled search runs once is measured on these clients, and isn't a theorem.
- `same-next` and the checkpoint are for searches from the beginning. For any other pair of sessions they need CA11J's `Alike`.

## 7. Recommendation

1. **Offer the number with both stores in the shared session**, as `more-counted-in` beside `more-in`. This is a shared change for the next design round.
2. **Take the counts of a compiled client into that change.** The theorems held while the search ran three times.
3. **Add wrappers to CA11J's rule for clients:** a function that rebuilds the reply must be opaque.

## 8. Reproducing this

- `cd agda/clients && agda CA21A/Exact.agda && agda CA21A/Controls.agda`
- `agda/caf2/run.sh roots $(cat agda/ca21a/roots.txt)`
- `python3 agda/ca21a/run.py check`, and `python3 agda/ca21a/run.py measure DIRECTORY`
- `python3 agda/caf3/gate.py inventory --base c48309a1e6ad5744a1ea54d5d133a3edde6903cf`
- `CLEAP_AGDA_BASE=c48309a1e6ad5744a1ea54d5d133a3edde6903cf agda/scripts/check.sh`

All run in the shell of `agda/toolchain.nix`. The third is run by hand. CI runs the last one's eight parts.
