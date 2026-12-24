# Report: step CA11C (compressed decision paths)

24 December 2026 · Claude for Timothy Barbour · Brief [CA11C](../TASK-AGDA-AFTER-474.md#ca11c) · Trace [CA11C](../trace/CA11C.md) · Base `fed8504` · Sources [`agda/clients/CA11C/`](../../agda/clients/CA11C), [`agda/test/refused/CA11C/`](../../agda/test/refused/CA11C), [`agda/ca11c/`](../../agda/ca11c)

## 1. Answer

**A trie with compressed paths removes the plain trie's loss on long identities, and keeps nearly all of its gain elsewhere.** The search with it returns exactly the outcome of the present search: the same answers in the same order with the same status, for every tree and every fuel. That is proved in the compatible core.

Elapsed milliseconds, medians of seven, all with the runtime's own `join`:

| Generated program | List | Plain trie (CA10D) | Compressed |
| --- | ---: | ---: | ---: |
| 3 choices after 100 000 calls | 14.4 | 35.1 | **14.6** |
| 8 choices after 100 000 calls | 40.5 | 92.5 | **27.9** |
| 64 choices after 100 000 calls | 2054 | 625 | **164** |
| triangle 128, fuel 129 | 361 | **56.7** | 59.3 |
| `upTo 1500` | 6176 | **155.7** | 163.7 |

- **Against the list** it is level up to about 4 choices on a path and faster from there on. The one exception is a tree written by hand in which 3 or 4 long words part only near their ends: there the list is 10 to 36% faster.
- **Against the plain trie** it is up to 15% slower where identities grow by two bits at a time, as in `upTo` and the triangle. It makes half as many nodes there, and gains nothing by it.
- **Memory** is about the list's, or less. In the third row the plain trie allocates 917 MB, the compressed one 11.

**Recommendation:** if the study is to have one store besides the reference list, take this one and not the plain trie. It needs no rule for choosing a store by the shape of the search. This rests on the times above and not on the number of nodes. Whether the store in use changes is Tim's decision, after the joint review. No shared file is changed here.

## 2. The structure

```text
leaf                      the empty trie, one constant
node label value l r      all bits up to the node; its value, if a key ends there; what follows a `false`, and a `true`
```

The bit that chooses a side isn't repeated in the label below it. [`meet`](../../agda/clients/CA11C/Compressed.agda) walks a label and a key together and says how they part. An update does one thing in each case:

| Label and key | Update | New nodes on top of the path |
| --- | --- | --- |
| equal | the value is replaced; all below stays | 0 |
| the label ends first | go on below, on the side of the key's next bit | 0, or 1 at a `leaf` |
| the key ends first | the key itself is the upper label, with a value; the old node goes below it | 1 |
| they disagree | a node without a value, for the common bits, and the two remainders on its sides | 2 |

**A key put into an empty trie is not copied,** and remainders are the ends of the two words themselves. Only a disagreement copies bits, and only the common ones.

## 3. What is proved

All modules are `--safe --cubical-compatible`, with fatal warnings.

| Statement | Name |
| --- | --- |
| A lookup after an update, for any two keys, by the runtime's own test of identities | `Agreement.at-put` |
| CA9B's three laws, for values of any type | `Store.tries-lawful` |
| Every sequential client gets the same result as with a list, and as with CA10D's trie | `Store.as-lists`, `as-plain` |
| Related states stay related under any update; the two sides of a choice each by itself | `extend`, `left-successor`, `right-successor` |
| **The ordered outcome is that of `search n []`**, with the strict `join` and with the one that waits | `same-outcome`, `same-waiting` |
| The same against CA10J's four searches; the certificate and CA10F's closed form are carried over | `Joined.as-others`, `answers-compressed`, `closed-compressed` |
| A node without a value has two sides | `Size.put-compact` |
| An update adds at most two nodes, however long its key is | `put-nodes`, `built-nodes` |
| All labels together are no longer than the words that the list holds | `put-bits`, `built-bits` |

The agreement has no premise on the keys, the tree or the fuel. The proof goes bit by bit along label and key: an update passes a shared bit unchanged (`put-under-false`, `put-under-true`), so only the four ways of parting are left.

## 4. Controls

| Case | Accepted | Refused, or shown wrong |
| --- | --- | --- |
| Empty key, before and after others | `at-root`, `root-keeps-below`, `root-shadowed` | |
| A key ending inside a label, in both orders | `one-trie`, `inside-a-label` | `InsideLabel`: a lookup that finds a decision nobody made. `ReplacedLabel`: an update that loses the longer key |
| Shadowing | `shadowed-below`, `shadow-keeps-below` | |
| Keys that part in the last bit | `last-bit`, `not-at-the-split`, `split-filled` | `ForgottenPrefix`: a split that forgets the common bits |
| Repeated decisions; a cut on one side | `revisited`, `independent`, `half-cut` | |
| One side's decisions handed to the other | `leaking-unseen` (on `upTo`) | `LeakingSibling`; `leaking-seen` (on the triangle) |
| Successors of the two sides | `right-side` | `CrossedSuccessor` |

**The compiled check sees faults too.** With the common bits forgotten in the runtime code, 10 of 212 requests are answered wrongly, and with a key inside a label taken for its node, 10 again. The second fault doesn't show on the triangle or `upTo`. It needs a shorter identity after a longer one that it begins, as in `pairs k 0`, which is new here.

## 5. Counts

[`Count`](../../agda/clients/CA11C/Count.agda) walks the search with all three states and counts comparing, splitting and copying apart. An update counts only if a later choice looks at it, as in the compiled lazy program.

| Request | Lookups | List: calls of `sameID` | Trie: nodes visited, copied | Compressed: calls of `meet` in lookups, in updates | Splits | Bits copied | Nodes made |
| --- | ---: | ---: | --- | --- | ---: | ---: | ---: |
| `upTo 600` | 600 | 71 999 800 | 360 000, 359 400 | 359 400, 358 202 | 0 | 0 | 179 700 |
| triangle 128 | 16 768 | 59 484 096 | 1 484 928, 765 056 | 1 476 544, 727 552 | 8 382 | 4 414 | 382 526 |
| 3 choices, 100 000 calls | 3 | 600 014 | 400 013, 400 010 | 400 010, 200 004 | 0 | 0 | 3 |
| 64 choices, 1000 calls | 64 | 4 123 392 | 130 222, 130 158 | 130 158, 128 030 | 0 | 0 | 2 016 |
| two draws from 8, 1000 calls | 44 | 169 416 | 56 396, 86 382 | 56 352, 42 308 | 20 | 20 | 252 |
| `far 8 1000` (by hand) | 8 | 28 084 | 7 036, 7 035 | 7 028, 6 021 | 6 | 1 000 | 34 |

- **Every bit of a shared prefix is still inspected,** as the review expected: once in the lookup, once more in the update. Compression saves the copying and the memory for it, and no comparing against the plain trie. The list compares the prefix once for each earlier choice.
- **The counts are checked twice.** For 61 requests a Python account that builds no trie gives the same nine numbers. It works from the set of keys and their common prefixes. For six requests GHC's profiler saw the counted calls of `meet`: exactly in five, and 5 760 of 5 816 on the triangle, since an update is needed only as far as a later lookup goes.

## 6. Measurements

`python3 agda/ca11c/run.py measure 7`, in the pinned toolchain: Intel Xeon at 2.60 GHz, four processors, nothing else running, Agda's own GHC flags and `-rtsopts`, limits of 60 s and 4 GB, one warm-up, seven interleaved rounds. No run was stopped. The times were taken on `c524fd6` with this step's files; PR 481, merged since, changes no Agda module. The three stores are in one program and get the same trees. Before any timing, 7 579 runs printed what was expected, cuts included, and ordered answers and status of each timed request were compared for every store. For the requests with many searches these were status, number and sum. Raw samples and all rows, with ranges, processor time and allocation: [`recorded/`](../../agda/ca11c/recorded). Starting the program takes 4 ms of each figure.

**The common workloads, both joins.** Elapsed ms, median (range).

| Request | Join | List | Plain trie | Compressed |
| --- | --- | --- | --- | --- |
| triangle 128, fuel 64 (cut) | strict | 39.4 (38.6–41.7) | 19.3 (18.4–23.1) | 20.5 (19.1–23.2) |
| | waiting | 30.2 (30.1–30.9) | 10.6 (10.1–11.2) | 10.9 (10.6–11.8) |
| triangle 128, fuel 129 | strict | 361.5 (359.5–379.0) | 56.7 (56.1–62.2) | 59.3 (57.6–64.1) |
| | waiting | 338.5 (338.2–340.1) | 30.3 (30.0–31.8) | 34.8 (33.4–37.6) |
| `upTo 1500` | strict | 6176 (6153–6254) | 155.7 (145.0–162.6) | 163.7 (157.4–170.1) |
| | waiting | 6632 (6567–6693) | 58.4 (57.0–61.9) | 62.7 (61.2–67.7) |
| `upTo 1500`, first answer | waiting | 4.0 (3.8–4.5) | 3.9 (3.9–4.8) | 3.9 (3.8–4.5) |
| 3 choices, 1000 calls | strict | 3.9 (3.8–4.0) | 3.8 (3.7–4.8) | 3.9 (3.8–4.3) |
| 3 choices, 10 000 calls | strict | 4.5 (4.0–4.6) | 5.0 (4.9–5.8) | 4.5 (4.4–4.7) |
| 3 choices, 100 000 calls | strict | 14.4 (13.1–14.8) | 35.1 (33.4–36.9) | 14.6 (13.8–15.2) |
| | waiting | 14.1 (13.1–14.9) | 35.4 (32.8–36.5) | 14.4 (13.8–16.1) |

Of the last two rows, about 11 ms are the program's start and its 100 000 calls.

**Where the stores cross.** Strict `join`, elapsed ms. The number of choices k varies along a row, and the rows differ in how identities are related.

| Family | Store | k = 2 | 3 | 4 | 6 | 8 | 16 | 32 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Generated**, 100 000 calls: each word begins with the one before | list | 11.7 | 14.4 | 17.4 | 26.7 | 40.5 | 133.7 | 512.5 |
| | trie | 27.4 | 35.1 | 51.0 | 70.5 | 92.5 | 167.0 | 312.8 |
| | compressed | 12.0 | 14.6 | 17.8 | 22.4 | 27.9 | 46.9 | 85.9 |
| **Generated**, short words, 50 000 searches | list | 39.0 | 50.8 | 80.1 | 100.4 | 146.7 | 589.7 | 3571 |
| | trie | 38.8 | 46.8 | 74.6 | 101.9 | 131.5 | 342.2 | 966.5 |
| | compressed | 40.2 | 49.3 | 76.5 | 102.6 | 141.3 | 388.2 | 1081 |
| **By hand**: 100 000 common bits, then all part (`far`) | list | 13.5 | 18.0 | 22.1 | | 59.2 | | 2704 |
| | trie | 13.8 | 24.4 | 30.2 | | 73.4 | | 355.8 |
| | compressed | 13.3 | 19.8 | 30.0 | | 58.1 | | 350.9 |

- **Long words:** the compressed trie leaves the list behind at 5 choices (19.9 against 21.2), the plain one between 16 and 32.
- **Short words:** the three are level up to 8 choices. A search of few choices neither gains nor loses by the store.
- **Its worst case is `far`** at 3 and 4 choices. The first disagreement copies the common 100 000 bits, and the list has only a few words to compare. By 8 choices they are level.
- **Two draws after 100 000 calls** (`pairs`, whose words part early): 8 choices take 97, 294 and 73 ms, and 16 take 710, 1203 and 286.

## 7. What long words keep alive

Greatest live memory in MB, sampled every 64 KB in separate runs (`run.py memory`):

| Request | Join | List | Plain trie | Compressed |
| --- | --- | ---: | ---: | ---: |
| 3 or 32 choices, 100 000 calls | either | 4.7 | 11.2 or 11.3 | 4.7 |
| triangle 128 | waiting | 2.45 | 2.48 | 2.48 |
| `own 32 100000`, words that share no memory | waiting | 147.5 | 11.2 | **9.6** |
| `far 32 100000` | waiting | 75.7 | 5.6 | **4.8** |
| `own 32 100000` | strict | 147.0 | 154.0 | 147.4 |

- **A label is a piece of the original word, and it keeps only that piece.** Its cells run to the end of the word, and so does the label. A split drops the old cells before it, once a later lookup has made the copy. A label given by a word and a length would keep the whole word.
- **For generated programs the words cost nothing extra.** Each identity is the end of the ones made below it, so the computation holds these cells anyway.
- **The strict rows show the tree, not the store.** In the trees written by hand an answer not yet looked at holds the rest of its words, and the strict `join` keeps all such answers.

**A caution for older figures.** The option that CA10F and CA10J used for sampling collects again only when live memory has doubled. For 3 choices after 100 000 calls it gives 2.72 MB where finer sampling gives 4.72. So their live figures can be low by up to a half. On the triangle the fall from 10.4 to about 2.5 MB comes from the waiting `join`. With the `join` fixed, the stores are equal.

## 8. Trust and limits

- **Verified core:** `Compressed`, `Agreement`, `Store`, `Size`, `Joined`, `Controls` and `Deep`. **Executable support:** `Count` and `Workloads`, which no core module imports. All nine meet CAF2's core policy: `agda/caf2/run.sh roots` with [`roots.txt`](../../agda/ca11c/roots.txt) returns 0.
- **The driver** [`Main`](../../agda/ca11c/Main.agda) is outside both classes. It has the one postulate, for input and output, and takes `totals` from the support module `CA10F.Program`. `Agda.Builtin.Strict` enters there and nowhere else in this step.
- **Trusted for runs and times:** Agda's GHC backend, GHC, the parsing of requests, and the scripts, which aren't in CI.
- **`Count` isn't proved** to describe the search. It is compared as in section 5.
- **An error of mine that a test caught.** I had expected no generated program to put a key inside a label, and wrote the fault test that way. It failed on `pairs k 0`, and now asks for the fault to be seen.
- **Not covered:** programs with more than one long call chain, other machines, and a choice of store at run time. A combined lookup and update would inspect each bit once and not twice. I haven't built it. The scheduler and the demands of CA11B are for the joint review.

## 9. To repeat

```text
agda/scripts/check.sh                                                            # modules and refusals of this step included
agda/caf2/run.sh roots $(cat agda/ca11c/roots.txt)
nix-shell agda/toolchain.nix --run 'python3 agda/ca11c/run.py check'             # one minute; also: fault, counts, profile, memory
nix-shell agda/toolchain.nix --run 'python3 agda/ca11c/run.py measure 7 raw.csv' # ten minutes, on an idle machine
```

Run over `fed8504` with Agda 2.8.0.2, cubical 0.9 and GHC 9.12.4. The study's check accepts the nine modules and confirms the five refusals, in its part `studies1`. The parts `clients`, `generator`, `collision` and `routes` read none of these files; their result is in the PR's CI run.
