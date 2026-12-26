# Report: step CA22H (keeping the number of open requested keys)

26 December 2026 · Claude for Timothy Barbour · Brief: CA22H in `doc/TASK-AGDA-CA22.md` · Trace [`doc/trace/CA22H.md`](../trace/CA22H.md) · Base `cf83846a` · Sources [`agda/clients/CA22H/`](../../agda/clients/CA22H), [`agda/test/refused/CA22H/`](../../agda/test/refused/CA22H), [`agda/ca22h/`](../../agda/ca22h)

## 1. Answer

**Yes. A small index of the open requested keys gives CA18D's `need` at its root, and a draw updates it by following the digits of the drawn key once.** The two agree at the start (`start-need`) and after every draw (`draw`, `tracks-need`), for every request, every preset and every key drawn.

**It gives the same weights on CA20C's routes** (`weighed`). A walk with the index returns each end of the bounded search with the number that recounting gives. No coverage and no distinct keys are assumed.

**Compiled, it is up to about 60 times as fast on wide requests.** With 256 keys and 16 draws a request takes 0.25 ms, against 17.6 ms with recounting. With four keys, recounting is as good (section 5).

Everything but the driver and the reader of requests is in the verified core. No axiom, no change to earlier modules.

## 2. How it works

A key is a list of binary digits. The index is a binary tree over these digits. Each node says whether the key that ends there is open, and how many keys are open there and below.

- `start` enters the requested keys and then closes the keys decided before. A repeated key arrives at the node that it already has.
- `put` opens or closes one key. It makes the nodes on that key's way anew and shares the rest.
- `left-open` walks a tree of choices. It closes the drawn key once for each paid split, and both sides go on from that same value.

**A sibling can't disturb the other one,** because an index is a value that nothing changes.

## 3. What is proved

`Stands m ws s t` says that the numbers in the index `t` are right, and that its members are the requested keys that aren't in the set `s`.

| Statement | Name |
| --- | --- |
| `put` changes the given key only, and keeps the numbers right | `put-member`, `put-right` |
| Closing an open key takes one off | `put-count` |
| The number at the root is the length of CA18D's `open-keys`, for any set `s` | `stands-count` |
| It holds at the start, with presets and repeated keys | `tracks-start`, `start-need` |
| It is kept by a draw of any key with either bit: open, decided before, or not requested | `draw` |
| Then the number is `need` | `tracks-need` |
| Down a tree, at every fuel: the same ends as `Ends.ends`, each with `need` after its route | `left-open-is`, `weighed` |

**The decisions needn't be consistent with the request.** The theorem is about which keys are decided, not about their bits.

**The open keys themselves are not offered as a list.** The tree has them in the order of their digits, not of their first occurrence. A selector still needs `open-keys` for that order.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| A key requested twice, drawn twice, and a draw of a key that isn't requested | 3, 2, 2, 2, 1, 0 | `repeated` |
| A preset for a requested key, and one for another key | 2, 2, 1 | `preset` |
| Nothing requested | 0 | `nothing-asked` |
| Keys that are beginnings of each other | Counted apart | `beginning` |
| One side draws a key that the other side doesn't | 1, 1 and 2 left open | `lopsided-left` |
| Stopped by fuel | 2 left open at the halted end | `stopped` |

| Wrong account | Refuted by |
| --- | --- |
| One index for both sides, which goes on to the right as the left side leaves it | `not-one-index`, `LeakingSibling`. It doesn't show where both sides draw the same keys (`one-index-neighbour`) |
| A bare number, one less for each draw | `not-bare`, by a key that isn't requested |
| The width of the request | `not-width`, `RepeatedTwice` |

`LeakingSibling` and `RepeatedTwice` are refused files, each with an accepted twin.

**Tested by hand, not in CI.** Six faults were put into copies of `Index`, and Agda refused the proofs each time: a draw ignored, presets ignored, a repeated key counted again, two branches exchanged, a number not updated, and a drawn key opened again on one side.

## 5. Compiled

[`agda/ca22h/run.py`](../../agda/ca22h/run.py) compares the program with an account in Python that keeps a set of names. **14,400 requests with 42,138 ends agree,** with the index and with recounting. Of these, 4,800 repeat a key, 9,000 have a preset for a requested key, 11,520 have a key in their tree that isn't requested, and 6,924 stop somewhere. The leaking walk is wrong at 2,519 requests.

**What one request enters,** by GHC's own counting. Digits compared include the search's own look-ups of decisions.

| Request | Ends | Index: steps along keys | Index: digits compared | Recount: digits compared |
| --- | --- | --- | --- | --- |
| 4 keys, 2 drawn in a row | 3 | 14 | 1 | 29 |
| 256 keys, none drawn | 1 | 2,177 | 0 | 63,487 |
| 256 keys, 16 drawn in a row | 17 | 2,302 | 611 | 1,101,770 |
| 256 positions of 4 keys, 4 drawn | 5 | 587 | 7 | 5,110 |
| 64 keys, 8 drawn in a full tree | 256 | 2,180 | 6,182 | 1,046,822 |

"None drawn" is the cost of building the index: one walk along each requested key. After that 16 draws need 125 more steps.

**Times.** Seven rounds after a warm-up, interleaved, a new process each time, with 20 equal requests in it, on an otherwise idle container with four processors. The time is that of the whole process, and starting and stopping alone take 0.94 ms.

| 20 requests | Index: median ms (least to most) | Recount: median ms (least to most) | Allocated MB, index and recount |
| --- | --- | --- | --- |
| 4 keys, 2 drawn in a row | 1.19 (1.01 to 1.40) | 1.01 (0.86 to 1.28) | 0.40, 0.43 |
| 16 keys, none drawn | 1.12 (0.89 to 1.36) | 1.12 (0.90 to 1.41) | 0.69, 0.61 |
| 256 keys, none drawn | 4.75 (4.35 to 6.11) | 24.95 (23.98 to 29.73) | 14.8, 11.2 |
| 256 keys, 16 drawn in a row | 6.00 (4.74 to 7.42) | 353 (334 to 435) | 16.7, 28.1 |
| 256 positions of 4 keys, 4 drawn | 3.47 (2.83 to 3.73) | 5.10 (4.16 to 6.04) | 5.6, 5.8 |
| 64 keys, 16 others drawn | 2.76 (2.57 to 3.82) | 28.95 (27.86 to 34.28) | 4.7, 8.3 |
| 64 keys, 8 drawn in a full tree | 13.3 (10.7 to 14.6) | 292 (288 to 381) | 47.1, 105.8 |
| 64 keys after 256 shared digits, 8 drawn | 12.9 (12.2 to 19.2) | 722 (712 to 730) | 71.5, 31.6 |

- **The gain grows with the number of distinct keys and with the number of ends.** With few distinct keys there is little to gain, even in a wide request.
- **Long keys cost memory.** An index makes new nodes along the whole key, so with 256 shared digits it allocates twice as much as recounting. It is still far faster there.
- The most live data was 0.20 MB with the index and 0.52 MB with recounting.

All loads are in [`times.txt`](../../agda/ca22h/times.txt), and the raw samples in [`raw.csv`](../../agda/ca22h/raw.csv).

## 6. Limits

- The search still looks each drawn key up in its list of decisions. The index doesn't replace that.
- The index has a node for each digit. Chains without a branch aren't shortened.
- The number is kept, not the order. First occurrence would need a position at each key.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca22h/run.py record'`, then `measure 7 agda/ca22h/raw.csv` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca22h/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base cf83846ae29528ce7e2e739ab03a8aba67974fe8` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs the eight parts on the PR |

**Proved:** sections 1 to 3, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** entries and times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Use the index where a search counts or weighs many ends of a wide request.**
2. **Keep `need` for small requests and as the definition.**
3. **Change nothing shared.** Replacing `need` inside an earlier study is a step of its own.

No decision of Tim's is needed for this step to land.
