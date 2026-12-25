# Report: step CA16A (what compressed paths cost while right sides wait)

25 December 2026 · Claude for Timothy Barbour · Brief [CA16A](../TASK-AGDA-AFTER-559.md#ca16a), narrowed (section 2) · Trace [`doc/trace/CA16A.md`](../trace/CA16A.md) · Base `207bcf8f`, checked again on main `b1fc7375` · Sources [`agda/clients/CA16A/`](../../agda/clients/CA16A), [`agda/test/refused/CA16A/`](../../agda/test/refused/CA16A), [`agda/ca16a/`](../../agda/ca16a)

## 1. Answer

**The stream with compressed paths gives the right answers. On programs with left recursion it holds memory quadratic in the depth, and it is still the better store there unless memory is short.** When a program's recursive call stands on the left of its choice, all right sides wait until the search has reached the bottom. Each of them holds its own copy of the decisions above it. For a chain of n choices that is n(n − 1)/2 nodes, which is proved for one generated program and every n.

| `climb`, all answers and then the status, with the stream | 1,000 choices | 2,000 choices |
| --- | ---: | ---: |
| List, most live memory | 0.23 MB | 0.43 MB |
| Compressed paths, most live memory | 19.64 MB | **78.90 MB** |
| List, time | 1.5 s | **13.8 s** |
| Compressed paths, time | 0.09 s | 0.37 s |

`climb` is `upTo` with the two sides of its choice exchanged. On `upTo` and `triangle` the stores hold about the same.

**The strict search has a cost of similar size here, for another reason.** It keeps all answers before the client reads one, and a generated number k that nobody has read is a chain of k unfinished steps (section 6). The stream doesn't have this cost.

**So compressed paths remain a good second store**, and their limit is now known. The list saves memory on such a program and pays with time. Nothing here changes a default, a selector or a shared module.

## 2. How this differs from the brief

Astra's brief asked for a private walk over the compressed store, with a proof that it agrees with CA13A's walk over the list. It was written on `699aec04`. Before this step started, PR 586 had put exactly that into the study: `CA11J.Streams` has one walk for every store, and `CA11J.StreamsCertified` proves the agreement, `fold`, `take` and `final`. A second walk would have repeated it.

So this step starts from current main and adds what was still missing: the controls and the mutant that the brief lists, the evidence on memory, and the cost above. The coordinator agreed to this scope.

| Asked for | Where it is |
| --- | --- |
| Agreement at any tree, fuel, related decisions, incoming status and continuation | `Agree.same` (PR 586). `Controls.related-walk` instantiates it for compressed paths |
| Equal answers, status, prefixes and fold | `one-stream`, `holds-any`, `take-is`, `fold-is` (PR 586) |
| The six controls, and the mutant | `Controls`; `SkippedRight` refused |
| Visited nodes, or an argument about the work | Section 4 |
| Memory on left chains and the generated triangle | Sections 3 and 5 |

I also considered a store that keeps the list on the sides that wait and compressed paths on the way down. It needs a walk of its own with two states, or it must rebuild a trie at each right side. That isn't small, so I left it out.

## 3. The cost, proved

The generator makes names from the path of calls. In `climb` each choice's name is the beginning of the next one's, two bits longer. A trie stores such names as a path without a branch, and a new decision goes to its end.

| Statement | Name in `Cost` |
| --- | --- |
| For any names, each the beginning of the next, an update makes as many nodes as its result has. So nothing is shared with the state before | `all-new` |
| At the first answer of `climb n`, the states of the waiting right sides have n(n − 1)/2 nodes together, for every n | `climb-holds` |
| At the first answer of `upTo 9`, one right side waits, with an empty state | the last line |

The list has no such cost: a new decision is one cell in front of the old list, and all states share the rest.

**`waits` is a model** of what the search holds. That the compiled program holds it is observed. GHC's census of the heap counts the live nodes at the first answer:

| `climb`, compressed, first answer | Live nodes seen | n(n − 1)/2 |
| --- | ---: | ---: |
| 250, stream | 31,125 | 31,125 |
| 500, stream | 124,750 | 124,750 |
| 1,000, stream | 499,500 | 499,500 |
| 2,000, stream | 1,999,000 | 1,999,000 |
| 1,000, strict | 497,894 | 499,500 |
| 1,000, waiting | 499,500 | 499,500 |

The census runs by a timer and can miss the peak by a moment. A node takes 40 bytes, so 2,000 choices hold 80 MB.

## 4. The same steps

The walk with either store makes the same steps. In the proof `Agree.same`, both walks take the same branch of the same subtree with the same fuel at each step. So they visit the same nodes of the tree in the same order and make the same decisions. They differ only in the cost of a lookup and of an update. This is read off the proof's cases; there is no theorem that counts the steps.

## 5. Memory

Most live MB for all answers and then the status, from one run each that collects after every 256 KB. These are lower bounds. The two numbers in a cell are at half and at full size: 1,000 and 2,000 choices, or `triangle` 64 and 128. All nine engines are in [`memory.txt`](../../agda/ca16a/recorded/memory.txt).

| Program | List, strict | List, waiting | List, stream | Compressed, strict | Compressed, waiting | Compressed, stream |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `climb` | 12.16 / 48.24 | 12.23 / 48.40 | 0.23 / 0.43 | 20.19 / 78.40 | 20.22 / 80.48 | 19.64 / 78.90 |
| Its tree, short names | 0.23 / 0.38 | 12.09 / 48.24 | 0.16 / 0.33 | 0.55 / 1.13 | 12.03 / 48.23 | 0.51 / 1.09 |
| The same, generated numbers | 12.15 / 48.25 | 12.21 / 48.39 | 0.23 / 0.44 | 12.15 / 48.25 | 12.21 / 48.37 | 0.57 / 1.21 |
| `upTo` | 11.96 / 48.06 | 0.29 / 0.53 | 0.13 / 0.22 | 12.20 / 48.37 | 0.31 / 0.56 | 0.14 / 0.24 |
| `triangle` | 1.64 / 10.53 | 0.67 / 2.45 | 0.27 / 0.96 | 1.65 / 10.59 | 0.68 / 2.48 | 0.29 / 0.98 |

- **With short names the store costs little.** The same tree with its choices numbered in binary holds about 1 MB. So long names that extend each other are what costs, and not depth alone.
- **The plain trie is worse** on `climb`, since it has a node for each bit: 124 MB with the stream at 2,000.
- **The store and the answers don't add up** in the joins with compressed paths. At the first answer the states are at their largest and there are no answers yet; later it is the other way round.
- **For the first answer alone** the cost is the same, since all right sides already wait then.

## 6. Why the strict search holds so much

I had expected the strict search with the list to be flat on `climb`, as CA13A had measured 0.4 MB on a left chain of 2,000. It held 48 MB. The census shows 12.01 MB of unfinished steps at 1,000 choices, and hardly anything else.

A generated number is lifted, and the search finds its constructors one by one. The answer k is `suc` of an answer that is itself still to be done, k times over. The strict search returns only when it has all answers. If the client reads them after that, all chains are alive together: 1 + 2 + … + 1,000 steps of 24 bytes are 12.01 MB.

CA13A's chain was written by hand, with finished numbers. To check this, `g` is that same tree with the same short names, whose numbers come from the generator. At 1,000 choices and with the list:

| Tree | Strict | Stream |
| --- | ---: | ---: |
| `b`: numbers written by hand | 0.23 | 0.16 |
| `g`: generated numbers | **12.15** | 0.23 |

So neither the names nor the store cause it. `upTo` has it too: 11.96 MB at 1,000. CA11J's report already showed 4.5 MB for `upTo 600` without a cause, and it saw the same kind of growth when a client only counts answers. **For Tim's decision that the strict join stays the default:** its results are as safe as before. A client that reads many generated answers holds less with the stream.

## 7. Time

Elapsed ms, median of 7 rounds with the range, on 4 processors of a shared cloud machine. All engines are in [`measured.txt`](../../agda/ca16a/recorded/measured.txt).

| Program, with the stream | List | Plain trie | Compressed paths |
| --- | ---: | ---: | ---: |
| `climb 1000` | 1,515 (1,286 to 2,131) | 113 (100 to 149) | 88 (72 to 121) |
| `climb 2000` | 13,842 (11,757 to 15,483) | 625 (566 to 800) | 374 (309 to 552) |
| `climb 2000`, first answer | 14,052 (12,233 to 17,884) | 690 (372 to 753) | 326 (276 to 452) |
| Its tree, short names, 2,000 | 62 (52 to 70) | 7 (6 to 8) | 7 (6 to 8) |
| `upTo 2000` | 14,465 (12,805 to 17,764) | 100 (94 to 148) | 135 (104 to 144) |
| `triangle 128` | 351 (327 to 448) | 39 (29 to 39) | 43 (34 to 47) |

- **With generated names the list is slow.** A lookup compares the wanted name with every decided one, and such names agree for most of their length. From 1,000 to 2,000 choices its time grew about ninefold. The tries walk down the wanted name once.
- **On `climb 2000` two thirds of the time with compressed paths is garbage collection** (249 of 374 ms). It is the price of the memory, and small beside what the list loses.
- **Compressed paths against the plain trie:** faster for all answers of `climb 2000`, and always smaller on `climb`. In the other rows the ranges overlap, and I claim no difference.

## 8. Predictions

They were committed before any clock was read. The second was wrong, and it was the one that mattered: I expected the list to win on `climb` at 2,000 choices. It loses by a factor of about 37. I had thought of the collector and not of the lookups in a long list of long names. The [trace](../trace/CA16A.md) has all five.

## 9. What could be done about it

- **Nothing, for most programs.** 80 MB at 2,000 choices on one path is affordable, and the time is good. The process then takes about 160 MB from the system.
- **Choose the list if memory is short,** by name: `stream-by list`. It is slow with long names.
- **A balanced map ordered by name** would copy a number of nodes that grows with the logarithm of the number of decisions, whatever the names are. Its comparisons would still read whole names. I haven't tried it. A third store would be Tim's decision.
- **The hybrid search needs its own measurement.** `CA11J.Rounds` keeps many waiting subtrees with their decisions, and it uses the list. With compressed paths each of them could hold its own copy, and lookups would be much faster. Which one wins is open.

## 10. Limits

- The theorem on the waiting sides is about `climb` and the first answer. `all-new` holds for any names of this kind.
- That the compiled program holds what the model says is seen on six runs, on one machine and one version of GHC.
- Live memory is seen at collections. It says nothing about resident memory, which is in the recorded runs.
- `climb` was written for this step. I know of no program of the study that has this shape.
- The controls are finite cases of a general theorem. They are there so that a change in the walk or the store shows at once.

## 11. Replay

The study's check covers the four modules and the refused one. The programs are run by hand:

```
nix-shell agda/toolchain.nix --run 'python3 agda/ca16a/waiting.py check'       # 1 minute
nix-shell agda/toolchain.nix --run 'python3 agda/ca16a/waiting.py census'      # 2 minutes
nix-shell agda/toolchain.nix --run 'python3 agda/ca16a/waiting.py memory'      # 7 minutes
nix-shell agda/toolchain.nix --run 'python3 agda/ca16a/waiting.py measure 7 samples.csv'      # 20 minutes, alone on the machine
python3 agda/ca16a/waiting.py summary agda/ca16a/recorded/samples.csv
```
