# Report: step CA28O (an unknown status is "cut", with a certificate)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA28.md` (PR 1037), CA28O · Builds on [CA20F](REPORT-CA20F.md), [CA23Q](REPORT-CA23Q.md) and [CA27B](REPORT-CA27B.md) · Trace [`doc/trace/CA28O.md`](../trace/CA28O.md) · Base `0e52264b333c6792dc9b4274f193e8565a3c24c0` · Sources [`agda/clients/CA28O/`](../../agda/clients/CA28O), [`agda/test/refused/CA28O/`](../../agda/test/refused/CA28O), [`agda/ca28o/`](../../agda/ca28o)

## 1. Answer

**For a chain of independent `upTo` draws, one pruned search now gives the ordinary search's whole outcome**: the same answers in the same order, and the same status (`ChainsRight.chain-right`). This holds for every solver budget and every fuel. There is no second search. Where the evidence doesn't know the status, the client says "cut".

**It says so only with a certificate**, which is a path that asks for every key of the sum. The type of `ask-certified` demands it. A chain has one, and it costs nothing at run time.

**Settling is what it saves.** For a long payment that nothing pays, it took 6 ms. CA19F's settled client took 486 ms, and so did a solver budget of zero. The ordinary search took 700 ms.

**Earlier decisions need care, and there is a way round.** A draw that was decided for a value blocks the path, and "cut" would be wrong. If the decisions are taken into the numbers before the search, every chain has a certificate again, whatever was decided (`chain-after-right`).

It is a study in the verified core. Nothing that landed is changed, and no default moves.

## 2. How it is built

- **The search** (`Use.one-search`) is CA23Q's, with the keys of the sum and the sum's evidence, as it landed.
- **`ask-certified`** takes the certificate of the route, CA27B's `Through-route`. An unknown status becomes "cut". The certificate isn't looked at when it runs.
- **`ask-tried`** takes only a path. If the status isn't known, it follows the path through the numbers of the sum (`Way`). A good path gives "cut". A refused one leaves the status unknown. The test comes with its proof, both ways, so it can't be wrong.
- **`Preset`** takes earlier decisions into the numbers of the query. A choice that was decided disappears, with the side that isn't used. Then the search begins with nothing decided.

## 3. What is proved

| Statement | Name | Premise |
| --- | --- | --- |
| The certified client is the ordinary search, for every offer, budget and fuel | `Right.ask-right` | the certificate |
| The same after any decisions | `Right.after-right` | the certificate of the query with the decisions taken |
| A path that is tried: the answers are equal, and what is told is right | `Right.tried-is-right`, `tried-after-right` | none |
| A path that is a certificate is never refused, and then the status is always known | `Right.tried-knows`, `tried-after-knows` | the certificate |
| **Every chain, for every budget and fuel, and after all decisions** | `ChainsRight.chain-right`, `chain-after-right` | the draws are `upTo` of numerals |
| `change` and `wider`, for all arguments | `ChainsRight.change-right`, `wider-right` | none |
| A search after some decisions is the search of the tree with them taken, for every tree | `PresetRight.same-search` | none |
| The guard's tree with the decisions taken is the guard of the numbers with them taken | `PresetRight.after-guard` | none |
| Taking the decisions loses no certificate, for any numbers | `Chains.before-is-enough` | the path agrees with the decisions |
| A solver budget never adds a visit, against a budget of zero | `Right.visits-less` | none |

## 4. What is refused

| Case | Keys | The search ends with fuel | "Cut" without a certificate | What is told |
| --- | ---: | ---: | --- | --- |
| `bundle` with `x` up to 2: `y` goes up to `x` | 4 | 3 | wrong (`unfounded`) | unknown |
| `change 9 2 1` after `x` was decided for its first value | 2 open | 1 | wrong (`blocked`) | "exhausted", once the decision is taken |

- **No path at all gives a certificate in these cases** (`no-way`, `no-way-before`). It would have made the search pay for all keys, and the search ended with less.
- **Passing neighbours.** `bundle` with `x` up to 1 has a certificate, but not for the path that always goes on. The user names the path (`branching-less`). After the other decision for `x`, `change` has one even before the decision is taken (`went-on`).
- **A decision can also open a way.** With `x` decided, `bundle` is a chain (`opened`).
- Refused files: `Dependent` (`bundle` as a chain), `Blocked` (a path after the decision for a value) and `Unfounded` (the conversion without a certificate).

## 5. How often it matters

The compiled program was compared with an account in Python on 259,120 requests, 185,472 of them after decisions. All agree. Each row counts choices of arguments, decisions, budget and fuel.

| Query | Choices | Unknown by the evidence | Then "cut", path always on | Path off at the first key | Unknown although the search ends |
| --- | ---: | ---: | ---: | ---: | ---: |
| `change` | 3,440 | 477 | 477 | 117 | 0 |
| `wider`, with an unused draw | 3,416 | 312 | 312 | 94 | 0 |
| `shown`, a draw behind the test | 1,320 | 175 | 175 | 175 | 0 |
| `bundle`, a dependent draw | 1,584 | 307 | 21 | 75 | 162 |
| `weighed`, a number computed from another | 528 | 45 | 0 | 0 | 0 |
| `change`, after decisions | 8,064 | 1,089 | 1,089 | 852 | 0 |
| `wider`, after decisions | 6,264 | 552 | 552 | 411 | 0 |
| `shown`, after decisions | 5,220 | 477 | 477 | 477 | 0 |
| `bundle`, after decisions | 7,776 | 903 | 527 | 565 | 48 |
| `weighed`, after decisions | 2,044 | 163 | 0 | 0 | 0 |

**The condition is too strict for `weighed`.** Unknown was always "cut" there, but a side that isn't used repeats a key of the path, and CA27B's condition refuses that.

**Wrong programs.** The same comparison was run on copies with one definition changed. The unchanged copy differs nowhere.

| What is wrong | Replies that differ |
| --- | ---: |
| an unknown status is told as exhausted | 2,430 |
| a refused path is believed | 2,604 |
| a good path isn't used | 6,396 |
| the pair behind the test keeps its old numbers after decisions | 27,794 |
| the solver's budget is as large as the fuel | 4,554 |
| one unit of fuel less | 31,815 |

## 6. The work

Calls of the pruned search / constraints looked at / calls of the ordinary search as a second one. GHC counted them. The budget is 8.

| Case | Fuel | Certified | Settled, CA19F | Budget zero | Ordinary |
| --- | ---: | ---: | ---: | ---: | ---: |
| nothing pays, `wider 90 20 40 20` | 40 | 1 / 2 / 0 | 1 / 2 / 7,191 | 7,843 / 0 / 0 | 7,191 |
| three answers, cut, `wider 75 20 40 20` | 40 | 118 / 179 / 0 | 118 / 179 / 5,634 | 7,861 / 0 / 0 | 7,209 |
| the same, and it ends | 80 | 118 / 179 / 0 | 118 / 179 / 0 | 12,072 / 0 / 0 | 11,169 |
| cut in the part that is walked, `wider 40 20 40 20` | 40 | 1,171 / 1,053 / 0 | 1,171 / 1,053 / 0 | 8,431 / 0 / 0 | 7,779 |
| long, nothing pays, `change 300 120 60` | 120 | 1 / 2 / 0 | 1 / 2 / 160,371 | 165,923 / 0 / 0 | 160,371 |
| first draw decided, `wider 90 20 40 20` | 15 | 1 / 2 / 0 | 1 / 2 / 151 | 168 / 0 / 0 | 152 |
| dependent draw, `bundle 12 200 6`; the certified column is the refused path | 12 | 1 / 2 / 0 | 1 / 2 / 2,531 | 3,109 / 0 / 0 | 2,531 |

Milliseconds, median and range of seven interleaved rounds after a warm-up, and allocated megabytes. The process alone takes 3.3 ms (3.2 to 4.0), which is included.

| Case | Certified | Path tried | Settled, CA19F | Budget zero | Ordinary |
| --- | ---: | ---: | ---: | ---: | ---: |
| nothing pays | 3.3 (3.2 to 3.9); 0.6 | 3.5 (3.2 to 4.0); 0.6 | 9.0 (8.4 to 10.4); 4.0 | 8.6 (8.4 to 10.7); 3.7 | 10.4 (9.9 to 12.0); 19.9 |
| three answers, cut | 6.3 (6.0 to 7.7); 5.0 | 6.4 (5.6 to 6.5); 5.1 | 9.9 (8.6 to 12.7); 7.7 | 8.7 (8.6 to 11.5); 4.0 | 10.9 (10.5 to 13.4); 20.0 |
| the same, and it ends | 6.2 (5.8 to 8.3); 5.1 | 6.4 (5.6 to 9.8); 5.1 | 6.3 (6.1 to 8.1); 5.4 | 12.7 (11.5 to 16.3); 5.2 | 13.8 (13.2 to 14.7); 24.8 |
| cut in the part that is walked | 9.2 (8.6 to 9.7); 12.3 | 8.6 (7.9 to 13.0); 12.3 | 9.9 (8.6 to 11.3); 15.3 | 9.7 (9.1 to 13.2); 3.7 | 11.8 (10.8 to 15.6); 20.1 |
| long, nothing pays | **6.2** (5.2 to 11.7); 4.4 | 5.8 (5.2 to 7.4); 4.4 | **486** (482 to 518); 80.7 | 488 (483 to 672); 71.0 | 701 (687 to 715); 1,301 |
| first draw decided | 4.2 (3.3 to 5.7); 0.3 | 4.0 (3.3 to 4.0); 0.3 | 3.8 (3.7 to 4.8); 0.4 | 3.8 (3.8 to 3.9); 0.4 | 3.8 (3.4 to 4.1); 0.7 |
| dependent draw | none | 3.2 (3.1 to 4.4); 0.4 | 3.9 (3.8 to 5.3); 1.5 | 4.0 (3.8 to 4.5); 1.5 | 5.6 (5.0 to 5.7); 5.5 |

- **It gains only where the evidence doesn't know.** Where the search ends, or is cut in the part that is walked, all three clients with a solver do the same work.
- **Budget zero knows every status too**, but it visits every node. It was never clearly faster than the certified client.
- **Trying the path cost nothing that could be measured**, up to 180 keys.
- **Live memory** was at most 0.26 MB for the certified client, against 0.44 settled, 0.62 with budget zero and 0.46 for the ordinary search in the long case. It was sampled by forcing many collections, apart from the times (`recorded/memory.txt`).

Counts, times and memory are observed. The theorems of section 3 say nothing about time, except that a solver budget never adds a visit.

## 7. Limits

- **For a dependent draw nothing new is known.** Without a certificate the user settles, takes a budget of zero, or lives with "unknown".
- **The certificate is about the keys of the sum.** A draw that only the pair behind the test uses does no harm.
- **After decisions the numbers are copied** before the search. A session that decides one key at a time would do this at each step, and that wasn't measured.
- **One host, one build**: Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags. No request was stopped by a time limit.

## 8. Recommendation

1. **Offer the certified client by name for chains.** It is exact, and never does more searching than settling.
2. **Take earlier decisions into the query first.** Then a decision never costs the certificate of a chain, and the price is that of the keys that are left.
3. **Widen CA27B's condition to keys that repeat** if numbers like `weighed` matter. I would not do more for dependent draws.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca28o/run.py check'`, about four minutes; `measure 7 raw.csv` and `memory`, about three together; `fault`, about 25.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca28o/roots.txt)`. Inventory: `agda/caf3/inventory/CA28O.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=0e52264b333c6792dc9b4274f193e8565a3c24c0 agda/scripts/check.sh`. I ran its parts for the audit roots, the clients and the modules here. The rest is left to CI.
- Trusted: Agda and GHC of the pin, and the driver's one postulate for input and output. The core modules assume nothing.
