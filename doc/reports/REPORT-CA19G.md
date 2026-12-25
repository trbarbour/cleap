# Report: step CA19G (hints found once)

25 December 2026 · Claude for Timothy Barbour · Brief [CA19G](../TASK-AGDA-CA19.md) · Builds on [CA18B](REPORT-CA18B.md) and [CA15E](REPORT-CA15E.md) · Trace [`doc/trace/CA19G.md`](../trace/CA19G.md) · Base `c353322b` · Sources [`agda/clients/CA19G/`](../../agda/clients/CA19G), [`agda/test/refused/CA19G/`](../../agda/test/refused/CA19G), [`agda/ca19g/`](../../agda/ca19g)

## 1. Answer

**An index from keys to unknowns makes the pruned payment search 3.5 times as fast. Keeping the ranges makes no difference that I could measure.** CA18B's search skips subtrees that can't pay the target. To do so it looks for each unknown along a list, again and again. For the target 120 with 120 coins of one and 60 of two, median elapsed times:

| | Answers alone | Answers and status |
| --- | ---: | ---: |
| Reference, no pruning | 1,161 ms | 1,140 ms |
| Pruned, today's discovery | 478 ms | 3,956 ms |
| Pruned, with the index | 136 ms | 3,530 ms |
| Pruned, with kept ranges | 482 ms | 3,766 ms |
| Pruned, with both | 125 ms | 3,573 ms |

**But asking for the status undoes the gain.** The status says whether the fuel was enough. A skipped subtree doesn't know that, so CA15E counts the unknowns that are still open, for each skipped subtree. This takes more than three seconds here, and then every pruned search is about three times as slow as the reference.

**All variants give the same answers, in the same order, with the same status.** This is proved for every target, both bounds, all fuel and every solver budget (`asked-right`).

**So the index is worth having, but only together with a cheaper rule for the status.** The landed CA13D has one for this payment: the search is complete exactly if the fuel is at least the number of coins.

## 2. What changed

CA18B's search asks four questions about its keys and numbers. I made them a record, `Tools`, and wrote the search once for any tools. The four variants differ in the tools and in nothing else. The guard is read by CA18B's unchanged reader.

- **The index** is a binary tree in which a key is a path of bits. It answers which unknown has a key, and which unknowns a decision settles.
- **The kept ranges** are the least and largest value of each branch of a number, computed once and stored at the branch. The solver's bits for a coin are then found without entering a branch that can't fit.

| Theorem | What it says |
| --- | --- |
| `lookup-right` | The index finds what CA18B's list finds, for every key, and nothing where the list finds nothing |
| `tells-right` | A decision tells the solver the same bindings, in the same order |
| `kept-right`, `bits-right` | A kept range is CA18B's range, and the bits found with it are CA18B's bits |
| `after-decision` | After a decision, the value that the number then has lies in the range kept for that branch |
| `still-good` | The range of the whole number holds under every decision |
| `tools-agree` | Each of the four combinations agrees with today's discovery |
| `items-same`, `walk-same` | Tools that agree give the same hinted tree and the same settled outcome, for every sum |
| `asked-right` | For the payment, the outcome is CA11H's reference |

All of these are in the verified core.

## 3. Times

One host (Xeon, 2.3 GHz, four processors), one build with Agda's usual flags, nothing else running. Medians of seven rounds after a warm-up, alternating the order, each run in a fresh process. Each output was compared with an independent account. Nothing reached the time limit. "Landed" is CA18B's code as it stands. "Today" is my search with today's discovery, and it is the one to compare the changes with. About 3 ms of each figure is the start of the program.

**Answers alone, ms.** The three figures of a payment are the target and the most coins of one and of two. "Cut" means that the fuel is too small for all answers.

| Payment, fuel | Reference | Landed | Today | Index | Ranges | Both |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 120, 120, 60; 180 | 1,161 (1,113-1,209) | 686 (675-721) | 478 (464-606) | 136 (133-137) | 482 (459-576) | 125 (123-126) |
| 240, 120, 60; 180 | 1,082 (1,062-1,159) | 6.5 (5.8-8.9) | 6.3 (5.7-8.3) | 5.7 (5.2-7.2) | 5.1 (4.5-5.2) | 4.6 (4.5-4.8) |
| 241, 120, 60; 180 | 1,072 (1,052-1,158) | 4.8 (4.4-5.7) | 5.4 (4.4-6.1) | 4.7 (4.4-5.9) | 4.1 (3.9-4.6) | 4.6 (4.4-5.4) |
| 120, 120, 60; 90, cut | 423 (419-485) | 545 (536-577) | 375 (366-464) | 75 (73-96) | 372 (363-456) | 70 (69-72) |
| 241, 120, 60; 90, cut | 411 (406-474) | 5.2 (4.5-9.6) | 4.6 (4.4-5.9) | 4.8 (4.5-6.4) | 5.2 (4.0-6.1) | 4.6 (4.5-6.4) |
| 4, 4, 2; 6 | 3.5 (3.2-5.5) | 3.3 (3.2-4.6) | 3.4 (3.2-4.9) | 3.4 (3.1-4.6) | 3.3 (3.0-4.0) | 3.3 (3.2-3.6) |
| Weak guard: 120, 120, 1; 121 | 7.0 (6.1-8.2) | 31.1 (30.4-39.8) | 24.5 (23.7-25.8) | 9.9 (9.6-13.1) | 25.3 (24.4-31.1) | 10.1 (9.5-12.8) |

**Answers and settled status, ms.**

| Payment, fuel | Reference | Landed | Today | Index | Ranges | Both |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 120, 120, 60; 180 | 1,140 (1,115-1,386) | 5,417 (5,218-5,577) | 3,956 (3,728-5,375) | 3,530 (3,440-3,710) | 3,766 (3,736-5,178) | 3,573 (3,414-4,114) |
| 240, 120, 60; 180 | 1,091 (1,066-1,144) | 7.7 (6.7-8.8) | 6.4 (5.9-8.7) | 6.3 (5.7-7.9) | 5.2 (5.1-7.3) | 5.2 (4.6-6.6) |
| 241, 120, 60; 180 | 1,101 (1,072-1,118) | 5.2 (4.6-5.4) | 4.9 (3.9-5.4) | 4.6 (4.4-5.4) | 4.5 (4.0-4.8) | 4.5 (4.0-4.6) |
| 120, 120, 60; 90, cut | 428 (417-454) | 1,023 (968-1,292) | 1,398 (1,373-1,597) | 1,109 (1,074-1,182) | 1,405 (1,380-1,715) | 1,096 (1,073-1,268) |
| 241, 120, 60; 90, cut | 415 (409-541) | 283 (280-295) | 281 (278-291) | 285 (279-374) | 291 (279-299) | 289 (280-329) |
| 4, 4, 2; 6 | 3.3 (3.2-4.1) | 3.2 (3.2-4.7) | 3.4 (3.2-3.9) | 3.3 (3.3-4.7) | 3.4 (3.0-4.0) | 3.4 (3.3-3.8) |
| Weak guard: 120, 120, 1; 121 | 7.0 (6.7-7.4) | 257 (243-335) | 192 (185-240) | 171 (170-184) | 187 (184-196) | 172 (169-208) |

- **With one payment or none, the discovery hardly matters.** The pruned searches are done after a few nodes, and all five take 4 to 8 ms where the reference takes 1.1 s.
- **Where almost everything can pay, pruning loses,** also with the index: 9.9 against 7.0 ms without the status, and 171 against 7.0 with it. The index only makes the loss smaller.
- **The small payment** shows no difference. Its run is all start-up. By allocation the pruned searches lose, with 0.2 MB against 0.1.
- **The landed search is slower than mine with the same discovery** (686 and 478 ms), because compiled Agda reads its report by running the search again for each part. My result is a plain data type and avoids that.
- **At fuel 90 with a status, the landed search is quicker than mine with the same discovery** (1,023 and 1,398 ms). It looks at the status of the nodes it walked first, finds that the fuel ran out, and needs no skipped subtree. Mine settles them in the order of the tree.

## 4. Where the time goes

The table charges each part for the target 120 at fuel 180.

| Part | Cost |
| --- | --- |
| Keys, tools, index or ranges, and the first hint | Together about 2 ms and 4.6 MB of allocation at fuel 0, with and without the changes. Building the index can't be told apart |
| Lookups of unknowns | About 340 ms of 478, by the difference between today's discovery and the index |
| Finding ranges and bits | At most a few per cent of the profile. The kept ranges save 20% of the allocation (276 to 220 MB) and no measurable time |
| Search, solver and output | The remaining 125 to 136 ms. Half of it is comparing keys along the path, in the runtime. The solver's own store comes next |
| Settling the status | 3.4 to 3.5 s, for every variant with my search |

The profile of a separate build (`recorded/profile.txt`) gives shares and not times. With the status, 85% goes to comparing keys. For each skipped subtree, `opens` looks up all 180 unknowns along the path's decisions.

## 5. Memory

Not timed. The largest live data that any major collection found, in MB, so each is a lower bound.

| Payment, fuel | Reference | Landed: answers, with status | Today | Index | Ranges | Both |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 120, 120, 60; 180 | 0.71 | 0.44, 9.66 | 1.26 | 1.28 | 1.43 | 1.42 |
| 240, 120, 60; 180 | 0.58 | 0.41, 0.41 | 0.41 | 0.41 | 0.55 | 0.49 |
| 241, 120, 60; 180 | 0.58 | 0.20, 0.20 | 0.20 | 0.20 | 0.50 | 0.49 |
| Weak guard | 0.10 | 0.41, 0.41 | 0.41 | 0.41 | 0.50 | 0.49 |
| Fuel 0 | 0.05 | 0.32, 0.32 | 0.32 | 0.35 | 0.50 | 0.49 |

**The index keeps about 0.03 MB, and the ranges about 0.1 to 0.3 MB.** The landed report keeps every skipped subtree until its status is settled, which takes 9.7 MB. The other columns are the same with and without the status.

## 6. What was checked

- **Before timing:** 5,299 requests, none differs from CA11H's account, which solves the equation and doesn't search. They cover all 328 payments with at most three coins of one and two of two, at every fuel from none to one more than enough, and with the budgets 0, 1 and plenty. They also cover the eight timed cases. Each compares the ordered answers and the status, for every variant.
- **A stale range** (`StaleRange`, `stale-loses`): if the second branch gets the range of the first, the payment of 2 loses both its answers. Agda refuses the claim that it doesn't, and `stale-disagrees` proves that such tools don't agree.
- **Colliding keys** (`CollidingKeys`, `colliding-loses`): an index that looks at the first two bits of a key only finds another unknown, and the payment of 4 loses its answers. `colliding-disagrees` proves that it can't agree.
- **Accepted twins** stand beside both refused claims.

## 7. Limits

- **One payment.** The theorems hold for every sum that CA18B reads. The times are for its payment only.
- **The runtime's own lookup** along the path's decisions wasn't changed. It is now half of the time. CA10D's landed trie answers the same question.
- **The status rule is CA15E's.** I measured it and didn't replace it.
- **One host, one compiler.** Figures under 8 ms are mostly the start of the program, and I draw no conclusion from differences between them.

## 8. Recommendation

1. **Take the index** if the pruned search is developed further. It costs almost nothing to build or to keep.
2. **Leave out the kept ranges.** They add memory and proofs, and saved no measurable time.
3. **Don't offer the pruned search for a payment with CA15E's status.** Use CA13D's rule, or return the answers alone.
4. **Keep it for tight guards.** Where most branches can succeed, the plain search is faster.

Nothing here changes shared code, and this step needs no decision of Tim's to land.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca19g/run.py check'` takes about two minutes, `measure 7 <raw.csv>` nine, and `memory` three and a half. CI doesn't run them. The raw samples are in `agda/ca19g/recorded/samples.csv`.
- `agda/caf2/run.sh roots $(cat agda/ca19g/roots.txt)`: exit 0.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit: all eight parts passed.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. The driver is compiled with `-rtsopts` and Agda's own flags.
