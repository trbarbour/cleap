# Report: step CA20I (a request that says how much work it did)

26 December 2026 · Claude for Timothy Barbour · Brief [CA20I](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-CA20.md#ca20i) · Trace [`doc/trace/CA20I.md`](../trace/CA20I.md) · Base `790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54` · Sources [`agda/clients/CA20I/`](../../agda/clients/CA20I), [`agda/test/refused/CA20I/`](../../agda/test/refused/CA20I), [`agda/ca20i/`](../../agda/ca20i)

## 1. Answer

**A request can report the transitions that it made, from the run that answers it, at almost no cost.** The answers and the session are those of CA11J's `more`. The number is CA19J's `used-by`. Both are proved for every request and session.

**Nothing has to be counted.** The search already carries what is left of its quota. `ask-counted` returns that rest, and the number is the quota without it. Compiled, this adds about 25 bytes of allocation for each transition, to 472 or more, and no live data.

**This is the number that a client was missing.** With it, CA19J's exact checkpoint can be written down from the replies alone, and no list of requests has to be kept.

## 2. What is proved

For every type of answers, tree, session, request and list of requests, with the list store and limits raised by one. Names are in `CA20I.Exact`.

| Statement | Name |
| --- | --- |
| Without its number, a counted reply is the reply of `more` | `same-reply` |
| Its number is CA19J's `used-by` | `same-count` |
| Both for a list of requests: the replies are those of `serve`, and the total is `spent` | `same-replies`, `same-total` |
| The total of a history and a later one is the sum of the two, where the later one begins with the session that was left | `adds-up` |
| Before each transition counted, something was left to search. So none of them is an idle step of the specification | `none-idle` |
| The checkpoint made from the replies is CA19J's, and one request restores what the client had | `noted-is`, `noted-restores` |

A *transition* takes one open subtree a step further, or opens a round (CA14G). The definitions used are CA14G's `ask`, `ask-is` and `ticks`, CA11J's `more`, `serve` and `more-is`, and CA19J's `used-by`, `spent`, `checkpoint` and `restored`.

## 3. Smallest separating example

The tree `deep` has the answers 2 and 1. The first limit is 1. A client asks for 1 answer within 100, and then for 1 answer within 3.

| | Transitions reported | Quotas |
| --- | --- | --- |
| First request: the answer 2 | 3 | 100 |
| Second request: no answer | 3 | 3 |
| Together | 6 | 103 |

A checkpoint with 6 goes back to where the client was. One with 103 goes on and finds the answer 1, which the client never got. These are `the-sum`, `by-count` and `by-quotas`. The refused file `AddedQuotas` claims that the two agree.

## 4. Controls

In `CA20I.Controls`, with every number written by hand.

| Case | Name | Result |
| --- | --- | --- |
| Quota 0, or 0 answers wanted | `zero-quota`, `zero-demand` | 0 transitions, for every session |
| An early answer | `early` | 3 of 100. `WholeQuota`, which claims 100, is refused |
| Failures after the last answer | `only-failures` | 3 transitions without an answer are reported |
| Nothing left | `all-of-it`, `no-more`, `last-answer` | 9 transitions for the whole search, and 0 afterwards |
| A request that ends as a round opens | `before-the-round`, `just-opened`, `open-now` | 1 transition, no answer, both sides open |
| Requests divided differently | `divided` | 9 up to the end, and no more with 20 requests of one transition |

**Opening a round is one transition here**, however many subtrees wait for it. So a request ends before the opening or after it, and never within it. CA17B and CA18F have a search that can stop within it. It isn't covered.

## 5. The compiled program

[`agda/ca20i/run.py`](../../agda/ca20i/run.py) `check` passed:

- **Outputs:** 1,659 runs of ten clients printed the answers and numbers that a separate model in Python expects. The model has one event for each transition.
- **Generated trees, where choices repeat:** in 198 runs the answers were those of `more`. The total didn't depend on how the requests were divided.
- **No proof** is compiled into the client.

**Transitions that GHC counted**, without its optimiser. The search takes 2,047 nodes up to the only answer, and opens 10 rounds. So the number reported is 2,057 in total.

| Client | One request | Three requests within 700 |
| --- | --- | --- |
| `more`, without a number | 2,047 | 2,047 |
| Counted: both parts printed in either order, one part alone, or all requests at once | 2,047 | 2,047 |
| Wrong: a second walk for the number | 4,094 | 4,094 |
| Wrong: a copy of the request that isn't opaque | 8,187 | 7,486 |
| Wrong: the reply named in a `let`, and three parts used | 6,141 | 6,141 |

The wrong clients print the same text as the right one, so only the count tells them apart.

**Cost.** Seven rounds after a warm-up, clients interleaved, a new process each time. The time is that of the whole process.

| Load | Client | Median ms (least to most) | Bytes for each transition | Most live MB |
| --- | --- | --- | --- | --- |
| The only answer after 2^19 nodes, one request | `more` | 469 (432 to 554) | 472 | 78.2 |
| | Counted | 502 (482 to 765) | 496 | 78.2 |
| | Adds to a counter | 685 (626 to 795) | 578 | 109.7 |
| | Second walk | 942 (870 to 1,352) | 816 | 127.7 |
| The same, 525 requests within 1,000 | `more` | 514 (502 to 649) | 474 | 79.5 |
| | Counted | 505 (485 to 599) | 501 | 78.7 |
| | Adds to a counter | 538 (519 to 698) | 575 | 79.7 |
| | Second walk | 795 (770 to 860) | 821 | 82.1 |
| Complete tree of height 17, first 1,000 answers | `more` | 134 (129 to 151) | 608 | 29.4 |
| | Counted | 148 (127 to 178) | 632 | 29.2 |
| | Adds to a counter | 190 (155 to 212) | 713 | 36.6 |
| | Second walk | 264 (224 to 306) | 1,070 | 46.3 |

The time of the counted request differs from that of `more` by less than the rounds differ among themselves. **A plain counter is the worse way**: it holds more live data in one long request, 110 MB against 78. The likely reason is that its additions wait until the number is read.

Raw data are in [`recorded/raw.csv`](../../agda/ca20i/recorded/raw.csv), with the client whose number isn't printed as well. Allocation and live data are GHC's own figures. Live data come from separate runs with frequent collections, `-G1 -A256k -F0.1`. Built by the pinned Agda with GHC's flags `-rtsopts`, and for the counts also `-O0 -prof -fprof-auto-top`. The helper stops a run at its limits of time and memory, and none was stopped.

## 6. Limits

- The list store, steps of one, finite trees. The compressed store (`CA11J.RoundsStores`) isn't covered.
- The number is work in transitions, not time. The cost of opening a round grows with what waits, and it counts as one.
- `opaque` doesn't protect a client that names the reply in a `let`. The rule for clients is the one of `more`: match on the reply, or pass it to a function.
- That the compiled search runs once is measured on these clients, and isn't a theorem.
- The number says nothing about which tree or query it belongs to (REPORT-CA19J, 6).

## 7. Recommendation

1. **Offer the number in the shared session, by this method.** `CA11J.Rounds` could gain `more-counted` beside `more`, so that no client changes. This is a shared change for the next design round.
2. **Do the same for the compressed store at that time.** Its loop also carries the rest of its quota, but its proof is still to be done.
3. **Don't let clients add their quotas**, and don't run a search a second time to find its length.

## 8. Reproducing this

- `cd agda/clients && agda CA20I/Exact.agda && agda CA20I/Controls.agda`
- `agda/caf2/run.sh roots $(cat agda/ca20i/roots.txt)`
- `python3 agda/ca20i/run.py check`, and `python3 agda/ca20i/run.py measure DIRECTORY`
- `python3 agda/caf3/gate.py inventory --base 790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54`
- `CLEAP_AGDA_BASE=790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54 agda/scripts/check.sh`

All run in the shell of `agda/toolchain.nix`. The third is run by hand. CI runs the last one's eight parts.
