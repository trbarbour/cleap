# Report: step CA28N (a bound on the work before a first answer)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA28.md` (PR 1037), CA28N · Trace [`doc/trace/CA28N.md`](../trace/CA28N.md) · Base `6e98e1c3dd945540de99df884d82dddcf21c889b` · Sources [`agda/clients/CA28N/`](../../agda/clients/CA28N), [`agda/test/refused/CA28N/`](../../agda/test/refused/CA28N), [`agda/ca28n/`](../../agda/ca28n)

## 1. Answer

**The work of CA25O's client before its first answer is at most `search(k) + k · w + a`** (`first-answer-bound`), counted in nodes visited:

- `search(k)`: the nodes of both trees that the ordinary search visits up to pair number `k + 1`, or to its end.
- `w`: the client's own work at a pair that it refuses, at most.
- `a`: its work at a pair up to an answer, at most.
- `k`: how many pairs it may refuse before one is answered.

**Nothing less will do.** CA25O prepares nothing before the first answer, and still no number bounds this work, not even for clients that only test a pair (`quiet-not-quick`). The work grows with each part while the other two stay fixed: a long search for the first pair, a dear client, and many refused pairs (`late-search`, `late-client`, `late-count`).

**The count is what the compiled client does.** In eight calls counted with GHC's tool, the landed client visited exactly as many nodes as the account says.

**But nodes aren't time.** A visit took from 28 ns to 0.5 ms. Section 4 says why.

## 2. How it is built

**Work and then a stream** (`Later`). A `Later` is a number of steps and then a stream that is at its first answer or its end. `cost` is the number of steps. A `Road` is a search seen the same way, with every node that it visits and every success where it lies.

**The client** (`Client`) is CA25O's that waits without a limit, with each visit as a step. Without the steps it is the landed one, for all three checks (`unknown-same`). No scoped product and no policy of theirs is changed or used.

**The class of continuations** is `Small w`: at each pair a tree of at most `w` nodes. Tests are members with `w = 1` (`testing`). For these, `w` and `a` are the size of the tree. A caller with another client gives a proof of `Modest w a` for each pair.

**`k` is about the pairs of the ordinary search alone.** `Few g k` says that among its first `k + 1` pairs one is answered, or that there are no more than `k`. It doesn't mention this client or its work.

## 3. What is proved

| Statement | Name | Premise |
| --- | --- | --- |
| The bound above, for every check, tree, fuel and decision | `first-answer-bound`; for `Small w`: `small-bound` | `Modest w a` and `Few g k` |
| The exact work: the client's along the pairs of the search, up to the first answer | `delay`, `delay-unknown` | none |
| The client is CA25O's | `delaying-same`, `unknown-same` | the client with steps gives the same answers and status as the landed one |
| The stream is the search of the whole program | `search-measured` | none, for any continuation given as a tree |
| The pairs are the landed search's, with order, decisions and spare fuel | `pairs-are` | none |
| `search(k)` is at most the nodes of the first tree plus, for each of its leaves, those of the second | `upstream-bound`, `sized-bound` | none beyond the bound's |
| Some `k` always does: all pairs, and those refused before the first answer | `few-count`, `few-rejected` | none |

**What isn't in the count:**

- **Comparing keys.** Each visit to a choice looks its key up among the decisions so far.
- **The work after the first answer.**
- **Building the trees,** if that isn't done yet. Here they are made before.

## 4. Measurements

Medians of seven interleaved rounds after a warm-up, 42 requests, all for the first answer. The start of the program takes 3.1 ms. It is taken off, and repeated requests are divided. Most ranges are within 5% of the median. `recorded/` has all samples.

**`loose 40`, a test as the client.** It goes on from first numbers up to `j`, and they come from 40 down.

| The client goes on | Pairs refused | Nodes for the pairs | Work | Bound | ms | CA25O waiting for two, ms |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| from the first pair | 0 | 5 | 6 | 6 | 0.001 | 0.002 |
| not from the first number | 861 | 1,728 | 2,590 | 2,590 | 1.9 | 1.9 |
| not from the first ten | 8,610 | 17,235 | 25,846 | 25,846 | 20 | 11 |
| only from the last one | 34,440 | 68,924 | 103,365 | 103,365 | 128 | 14 |
| never | 35,301 | 70,642 | 105,943 | 105,944 | 133 | 14 |

- **The bound is met exactly for tests** if there is an answer. If there is none, it allows one node too many.
- **The last column prepares a record after two refused successes,** so the bound doesn't speak about it. Preparing early is what makes a long wait short. A bound on the wait without preparing is no reason to wait.

**A dear client.** 861 pairs are refused, and the client has `q` choices on one key at each:

| q | Work | Bound | ms | ns for a visit |
| ---: | ---: | ---: | ---: | ---: |
| 10 | 12,072 | 19,830 | 2.2 | 190 |
| 100 | 89,652 | 174,990 | 4.4 | 49 |
| 1,000 | 865,452 | 1,726,590 | 24 | 28 |

The bound is twice too high here. It takes the size of the client's tree, and half of that are failures behind a key that is decided already.

**A long search for the pairs,** through `p` failures with a key each:

| p | The only pair is accepted: work | ms | ns for a visit | No pair at all: work | ms | ns for a visit |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 50 | 103 | 0.11 | 1,080 | 823 | 0.86 | 1,040 |
| 200 | 403 | 5.2 | 13,000 | 3,223 | 41 | 13,000 |
| 800 | 1,603 | 769 | 480,000 | 12,823 | 6,700 | 520,000 |

**Four times the work takes about 50 to 160 times as long here.** Each visit looks its key up in a list with up to `p` decisions, and these keys are up to `p` bits long. So the bound is one on visits. A bound on time needs the length of that list and of the keys as well.

**Counted in the compiled client** (`recorded/count.txt`), each time for the first answer: with `loose 12`, only the last number, 25 visits to the first tree, 2,175 to the second and 1,093 to the client's, together 3,293. That is the account's number, and it was the same in all eight calls. No record and no cut tree was made.

**The version with steps** costs up to 55% more time and allocates up to 18 times as much. It is there for the proof and the check, not for use.

**Live memory:** `loose 40` holds 0.43 MB in the landed client, 1.5 with steps and 1.5 in the stream of the whole tree.

## 5. Controls

**Closed cases by `refl`** with work counted by hand: the first pair accepted (4 nodes), the second (7), none (7), 40 failures before the only pair (44) and before none (43), a client with a tree of its own (11), no fuel, and a client that is cut.

**Bounds that leave a part out** are refuted: without the search, without the refused pairs, without the answer, and with the search up to the last refused pair only.

**Four refused files,** each with an accepted twin: `RefusedIsFree`, `SearchIsFree`, `TooFewRefused`, `NotSmall`.

**The compiled program** agreed with an account in Python on 51,860 requests, 29 of them with results written by hand. The account lists ways and joins them. It doesn't search. In 3,240 of the requests it compares the work, the refused pairs and the nodes for the pairs. None is above the bound, and 498 are equal to it.

**Seven wrong programs,** all noticed:

| Wrong | Requests that differ |
| --- | ---: |
| the nodes of the first tree aren't counted | 1,090 |
| a failure costs nothing | 508 |
| the work at a refused pair is forgotten | 721 |
| a split that can't be paid costs one more | 587 |
| the end of the client at a refused pair is forgotten | 287 |
| the search is counted up to the last refused pair only | 66 |
| the second tree is searched with the caller's decisions | 437 |

## 6. Limits

- **`k` is the caller's knowledge.** It can be computed, but that is the search itself.
- **The bound is for a client that waits without a limit.** With a patience it holds only as long as the patience lasts, and that isn't stated here.
- **Fuel doesn't bound the work.** A failure behind a decided key costs a visit and no fuel (`late-search` uses none).
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags, four processors. Time is measured and not proved.

## 7. Recommendation

1. **Don't promise a quick first answer because nothing is prepared.** Ask for all three parts.
2. **Use the bound for tests and other small continuations** where the caller knows about how many pairs fail. There it is exact or nearly so.
3. **Keep CA25O's patience of two as the default.** With many refused pairs it was nine times faster than waiting.
4. **If first answers matter with many decisions, look at the look-up of keys.** In the deep cases it is nearly all of the time.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca28n/run.py check'`, and `measure 7 raw.csv`, `memory`, `count`, `fault`. Each takes 1 to 7 minutes. `work` needs no compiler.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca28n/roots.txt)`. Inventory: `agda/caf3/inventory/CA28N.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=6e98e1c3dd945540de99df884d82dddcf21c889b agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
