# Report: step CA22J (a priced product inside a longer search)

26 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CA22.md`](../TASK-AGDA-CA22.md), CA22J · Trace [`doc/trace/CA22J.md`](../trace/CA22J.md) · Base `cf83846` · Sources [`agda/clients/CA22J/`](../../agda/clients/CA22J), [`agda/test/refused/CA22J/`](../../agda/test/refused/CA22J), [`agda/ca22j/`](../../agda/ca22j)

## 1. Answer

**A third search can start at every pair of CA20L's product, and the result is that of the ordinary search of the whole tree:** the same answers in the same order, the same status, for all fuel and all earlier decisions. The third search may depend on both values and read the keys of both trees again.

**Whether it pays depends on what the third search costs.** The product saves only the repeated search of the second tree.

- For the generated `tossed 60`, whose third draw is one coin, the time falls from 134 ms to 24 ms.
- For the generated `sums 24`, whose third draw goes through the first two again, the product takes 252 ms against 270, and the ranges overlap. There the second tree is less than half a percent of the search steps. I claim no gain.

**For the first answers, the kind of result matters and the product doesn't.** The runtime's `join` finishes the whole search before it gives one answer, and so does the product built on it. CA13A's stream needs a few steps. I made the product as a stream too, proved equal cell by cell. For `tossed 60` either stream gives its first answer in about 2 µs, where the search takes 53 ms.

## 2. The contract

`Separate t u` is CA20L's premise: the two trees have no key in common. `k` gives a tree for each pair.

| Statement | Name |
| --- | --- |
| The product with a third search is `search n δ (pair t u >>=ᵀ k)` | `continued-right` |
| The same for one bind after the other, `t >>=ᵀ λ a → u >>=ᵀ λ b → k (a , b)` | `nested-right` |
| The client at a pair may be anything that equals the search of `k`, so a product can stand inside a product | `Runs`, a premise of both |
| The stream decodes to the same outcome, and without earlier decisions it is CA13A's stream of the whole tree | `flowing-right`, `same-stream` |
| Both, for the generated `sums` and `tossed`, for every bound | `sums-right`, `tossed-right`, `sums-flow-right`, `tossed-flow-right` |

The proof goes through CA20L's `traces-right` and CA13I's `replayed`, as the brief asks. The program doesn't make a list of traces. It starts the third search where the pair is found.

## 3. What has to be threaded

At a pair the third search needs

- **the decisions** of the second tree's way, then those of the first one's, then the caller's, the newest first,
- **the fuel** that this pair has left: the limit, less the open decisions of both ways.

**What may be dropped:** decisions on keys that no continuation reads (`narrowed-runs`). For `tossed` that is every decision of the pair.

**Nothing else may.** For each key there is a continuation that notices if its decision is missing or differs (`decision-needed`). If the fuel is wrong by any number, some continuation notices that too, whatever was decided before (`fuel-needed`).

**The record is taken apart** into its rows and its greatest price (`offers-are`, `priciest-is` prove them equal to CA20L's). The rows can then come one by one. The greatest price needs the whole second tree, and only the status asks for it.

## 4. Measurements

Medians of seven rounds after a warm-up, elapsed ms. Ranges, allocation and every sample are in `recorded/`. Times include a few ms to start the program. All engines of a query give the same output, and each makes its trees once for all repetitions. "Replay" is CA20L's product with a list of traces, replayed by CA13I.

**Everything is asked for**

| Query | Limit | Repetitions | Search | Replay | Product | Stream | Product as stream |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `tossed 60` | 121 | 2 | 134 | 29 | 24 | 118 | 21 |
| `tossed 24` | 49 | 20 | 44 | 22 | 20 | 42 | 19 |
| `tossed 6` | 13 | 400 | 17.2 | 19.3 | 19.2 | 14.6 | 15.9 |
| `tossed 2` | 5 | 2,000 | 12.3 | 17.2 | 15.9 | 10.5 | 14.0 |
| `tossed 60` | 30 | 20 | 31 | 17 | 16 | 29 | 15 |
| `tossed 60` | 6 | 400 | 9.1 | 9.3 | 9.6 | 8.5 | 9.6 |
| `sums 24` | 96 | 1 | 270 | 255 | 252 | 237 | 223 |
| `sums 12` | 48 | 6 | 46 | 47 | 48 | 44 | 48 |
| `sums 24` | 12 | 100 | 45 | 46 | 47 | 43 | 45 |

- **Break-even.** For `tossed` it lies between the bounds 6 and 24. Below it the product is slower by up to a third.
- **`sums`** shows no clear difference. Only the product as a stream lies outside the search's range, at `sums 24`.

**The first answers.** Time for one request. The outcomes were asked for 20 times in one run and the streams 4,000 times, and the program's start of about 4.5 ms is included. It is most of the streams' time for one answer.

| Query | Asked | Search | Product | Stream | Product as stream |
| --- | ---: | ---: | ---: | ---: | ---: |
| `tossed 60` | 1 | 53 ms | 7.9 ms | 1.6 µs | 2.0 µs |
| `tossed 60` | 9 | 53 ms | 7.9 ms | 3.2 µs | 4.2 µs |
| `sums 12` | 1 | 6.6 ms | 6.7 ms | 2.1 µs | 2.3 µs |
| `sums 12` | 9 | 6.5 ms | 7.2 ms | 5.6 µs | 6.4 µs |

**Counted calls** in the compiled program, with GHC's coverage counters:

| Request | Engine | Steps in the two draws | Search steps below | Comparisons of keys |
| --- | --- | ---: | ---: | ---: |
| `tossed 60`, all | search | – | 14,883 | 8,514,744 |
| | product | 121 + 121 + 121 | 11,163 | 692,164 |
| `sums 24`, all | search | – | 135,625 | 30,138,230 |
| | product | 49 + 49 + 49 | 135,001 | 29,926,854 |
| `sums 24`, first answer | search | – | 135,625 | 30,138,230 |
| | stream | – | 6 | 25 |
| | product as stream | 2 + 2 | 4 | 22 |

The three figures of the product are the first tree, the rows of the second and its greatest price. For `tossed` the steps fall by a quarter and the comparisons of keys to a twelfth. Most of the time was in looking up decisions of the second tree again and again.

**Memory.** The most live memory for `sums 24`, sampled at collections: 15.3 MB for the search, 7.7 for the product, 9.1 for the stream, 1.3 for the product as a stream.

## 5. Controls

**Closed cases by `refl`** in `Controls`: a continuation that fails for one value, one that reads a key of each tree again, pairs with unequal fuel of which some can pay and some can't, and a cut that comes only from ways without an answer. Also `sums 1` and `tossed 1`, and the first answer from a second tree with 2^100 ways.

**Four wrong ways to thread** are refuted in `Controls` and put into the compiled program. All four are noticed: every continuation starts with the original budget (95 of 7,707 requests differ), and the decisions of the first tree, of the second tree or of the caller are left out (323, 403 and 363).

**Seven refused files**, each with an accepted twin: `OriginalBudget`, `FirstForgotten`, `SecondForgotten`, `FailedWay`, `DroppedKey`, `SharedKey`, `ZeroSum`.

**The compiled programs** agreed with an account in Python that lists all ways and filters them, on 7,707 small requests, 21 of them with results written by hand.

## 6. Limits

- **Two generated queries, made for this step.** Both have the same two draws and were chosen for a cheap and a dear third search. They don't show what queries of users are like.
- **The programs are split by hand** into two trees and a continuation. `split-sums` and `split-tossed` prove for every bound that this is the generated tree.
- **Independence is proved for these draws** (`separate-sums`). Other queries need their own proof of `Separate`, or CA20L's test.
- **`narrowed` wasn't measured.** It saves lookups and costs a pass through the decisions.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC, Agda's own flags and `-rtsopts`, four processors. Time and memory are measured and not proved.

## 7. Recommendation

1. **Use the product before a third search that is cheap** and doesn't go through the first two draws again. Otherwise the ordinary search does as well.
2. **For a client that wants the first answers, take the stream,** with or without the product.
3. **Never start a continuation with the limit of the whole search.** It gives answers that the search leaves out, and with too much fuel the status is wrong as well.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca22j/run.py check'`, and `measure 7 raw.csv`, `memory`, `count`, `fault`. Each takes one to three minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca22j/roots.txt)`. Inventory: `agda/caf3/inventory/CA22J.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=cf83846ae29528ce7e2e739ab03a8aba67974fe8 agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
