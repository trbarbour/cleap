# Report: step CA17C (keep what waits, then change once to restarting)

25 December 2026 · Claude for Timothy Barbour · Brief [CA17C](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-ROUNDS.md#ca17c) · Trace [`doc/trace/CA17C.md`](../trace/CA17C.md) · Base `8aa4ec4` · Sources [`agda/clients/CA17C/`](../../agda/clients/CA17C), [`agda/test/refused/CA17C/`](../../agda/test/refused/CA17C), [`agda/ca17c/`](../../agda/ca17c)

## 1. Answer

**The search can change over by itself, and the client can't tell from its answers.** It keeps the subtrees that wait, as CA14G's `Keep` does. When more than a threshold wait at the end of a round, it lets go of all of them and begins each later round at the root. Every round returns the same answers in the same order with the same status, for any threshold. This is proved for every finite tree.

**It saves memory only if the tree is built again from something small.** For an answer of price 18 beside very large failing trees, keeping had at least 77 MB live. With the threshold 1,024 and the tree built again, the most was 0.7 MB, and 0.09 MB after the change. With the root held it was 53 MB.

**The threshold bounds the number of subtrees, not bytes.** After the first round, a kept round never holds more than twice the threshold, and a round from the root at most its limit and one more. Both are proved. But in one generated query a single waiting choice held 4.8 MB.

**The price is time, on some trees.** On a bushy tree the change cost nothing that I could see (79 ms against 99 to 118). On a chain of 200 choices, changing at once took 206 ms against 13. A threshold of 1 avoids that, since only one choice waits there.

## 2. The smallest example

`sevens` has two equal answers, of price 3 on the left and price 1 on the right. One choice waits after each of the limits 0, 1 and 2.

| Threshold | Rounds that begin at the root | Answers by round |
| --- | --- | --- |
| 1 | None | nothing; 7; nothing; 7, and the search is exhausted |
| 0 | All but the first | The same |

**Changing in the middle of a round is wrong**, as the brief expects. In a tree with the answers 5 and 6, both of price 1, a client takes 5 and then restarts. From the last completed limit it gets 5, 5, 6 (`replayed`). If it takes the current limit for a completed one, it gets only 5 (`skipped`). The search here changes only when a round is over (`waits-for-the-end`).

## 3. The controller

`CA17C.Switch` is what runs. Its state has three parts:

- **The limit** of the present round. It is recorded apart from the machines, because neither of CA14G's knows it. When the round is over, it is the last completed limit, from which a restart must be silent.
- **A seed**, from which the tree is built.
- **One of CA14G's two machines**, unchanged.

`next θ` begins a new round, and does nothing while one is going on. It counts what waits, but looks at θ + 1 entries at most. More than θ means a change; exactly θ doesn't. It never changes back. Limits go up by one. Answers that weren't collected stay in the buffer. After the end, a search that restarts doesn't go through the tree again.

## 4. What is proved

| Statement | Name |
| --- | --- |
| For any threshold, first limit and number of rounds, the rounds are those of CA14G's keeping search and of its repeating search | `same-as-keeping`, `same-as-repeating`, `as-expected` |
| The run is a kept part followed by a repeating part. At each boundary of the kept part at most θ choices waited, and at the change more did | `Whole` |
| All transitions together are at most those of one search at the last kept limit, and a whole search for each round after it | `Whole.costs` |
| For any order of pauses, collections and requests for the next round: what was given and what is due are the answers of the rounds so far, in order, and each derivation within the limit is there once | `as-given`, `each-once` |
| When the search says that it has ended, that is every derivation of the tree | `complete` |
| A round after a kept one holds at most 2 θ subtrees if it is kept too, and at most its limit and one more if it begins at the root, at any pause | `bounded` |
| The same bound for every later round, and it never changes back | `repeats`, `stays` |

The agreement rests on CA14G's `changing`. The place where the run is cut comes from what the machine itself did, and isn't a premise.

**Why 2 θ.** With steps of one, each waiting choice becomes two items that can't pay for another open choice. Such an item ends, goes on, or waits. `twice` shows that 2 θ is reached. The first round isn't covered (`first-round-free`): with a high first limit it can hold as much as it likes.

## 5. The tree and its producer

In the proofs the tree is a value, and holding it costs nothing. In a program, a held root keeps every part that was explored. So the search takes a function `build` and a seed, and calls `build seed` in each round.

- **Agda functions are deterministic**, so `build seed` is the same tree every time, with the same names of its choices. The theorems use nothing else, and no premise is needed.
- **The seed must be small.** If it is the root itself, the proofs hold and the memory isn't saved. The programs `s` (seed: the root) and `w` (seed: a number) differ only in this.
- **Names matter as much as answers.** `other-names` builds the same choice under another name for the second round. A decision that was made before the search isn't found then, and the restart returns 1 instead of 2 and 3. A producer outside Agda, for example one that draws fresh names, would have to guarantee this.
- **The compiler could share the tree.** The seed is therefore part of the state, as in CA14G. The measurements show that nothing is shared.

## 6. Measurements

One host (Xeon, 2.1 GHz, four processors), one build. Medians of seven rounds after a warm-up, in changing order, elapsed ms with the range. Times include a few ms to start the program. `Never` is this program with a threshold that isn't reached.

| Request | Keeping (CA14G) | Never | Threshold | Restarting (CA14G), tree built again |
| --- | ---: | ---: | --- | ---: |
| Bushy: price 16 beside failing trees of 2⁴⁰ leaves | 99 (84-124) | 118 (100-169) | 1,024: 79 (65-96); 16,384: 93 (79-126) | 83 (70-89) |
| Chain of 200 choices | 13 (7-15) | 14 (8-20) | 0: 206 (167-410); 1: 9 (8-13) | 278 (188-417) |
| Generated triangle, 48, every answer | 14 (13-27) | 15 (13-18) | 8: 104 (77-126); 64: 15 (12-18) | 99 (79-128) |
| Generated: 8 choices after 100,000 calls | 41 (36-46) | 47 (41-56) | 0: 170 (153-198) | 206 (163-211) |

**Live memory**, in MB. The figures at boundaries are exact, after a major collection. "Most" is the largest that any collection found, so it is a lower bound.

| Request | Threshold, seed | Change after limit | Waiting then | Before the change: at the boundary, most | After it: as the new round begins, most |
| --- | --- | ---: | ---: | ---: | ---: |
| Bushy, price 18 | Never | | 131,072 | 39.9, 77.5 | |
| | 1,024, number | 11 | 2,048 | 0.71, 0.71 | 0.09, 0.09 |
| | 1,024, root | 11 | 2,048 | 0.83, 0.83 | 27.3, 53.5 |
| | 16,384, number | 15 | 32,768 | 10.0, 10.3 | 0.08, 0.08 |
| Triangle, 48 | Never | | 48 | 0.27, 0.27 | |
| | 8, number | 8 | 9 | 0.10, 0.10 | 0.09, 0.66 |
| 100,000 calls | Never | | 1 | 4.88, 4.88 | |
| | 0, number | 0 | 1 | 4.83, 4.83 | 0.05, 4.77 |

For "after it", the figure at the boundary is the largest over all later rounds.

- **The test is cheap.** `Never` tests every waiting choice at every boundary: 65,535 in all on the bushy tree. It allocated 47.2 MB against 44.4 for CA14G's program. Its median is 18% higher there, but the ranges overlap, and this difference includes the wrapper around the machines. A real threshold θ looks at θ + 1 entries at most.
- **A change isn't always a saving.** On the triangle the threshold 8 takes seven times as long and uses more memory than never changing (0.66 against 0.27 MB). In the query with 100,000 calls each round builds 4.8 MB again and drops it.
- **The check at the end of a round is late by one round.** On the bushy tree the threshold 1,024 was crossed by 2,048. That is the factor 2 of the proof.

## 7. Which threshold

The number that waits tells a bushy tree from a chain, and this is what matters for the cost of a restart. When the rounds double in size, all restarts together cost about as much as one more search. When they grow slowly, each restart costs nearly a whole search. A chain never crosses a threshold of 1.

**But it can be fooled.** A tree that first spreads out and then goes on as many long chains crosses the threshold and stays wide. From then on every step repeats everything. With four chains of six choices that is 217 transitions against 55 (`again-wide`, `kept-wide`), and it gets worse with their length. I didn't time such a tree. So take the largest threshold that the client can afford, and not a small one.

## 8. Controls

**Closed cases by `refl`:** threshold zero, exactly as many as the threshold, one more, never, no answers after the change, two equal answers in different rounds, rounds after the end, a full buffer at the change, `next` asked for too early, and the transitions on a chain (13 against 49) and on four chains side by side (55 against 217).

**Four refused files**, each with an accepted twin: `AboveNotEqual`, `MidwayRestart`, `OnlyThreshold` (at most θ subtrees), `OtherSeed`.

**The compiled program** agreed on 15,134 requests with CA14G's account, which sorts answers by their price, and with a recursive walk that counts rounds, transitions and subtrees. 918 of the runs change over. In 532 runs the driver `Marked` also looked inside. Each change came at the limit that the walk gives, and **each slice of transitions ran exactly once**. I counted this because a search that returns a record can be run several times by a compiled client without any wrong answer.

**Seven faults** put into the controller are refused by the proofs (`recorded/fault.txt`). The lost buffer is noticed by `Pauses` only, since the other proofs collect at every boundary.

## 9. Trust and limits

- **Verified core:** `Switch`, `Agreement`, `Pauses`, `Held`, `Controls`. **Executable support:** `Program`, which reaches `Agda.Builtin.Strict` directly and through `CA14G.Program`. **Drivers, outside both:** `ca17c/Main.agda` postulates input and output, `ca17c/Marked.agda` also a mark.
- **No bound on bytes or time.** A subtree is an unevaluated computation of any size. Decisions, answers that weren't collected, and a seed that is large count too.
- **The first round** isn't bounded by the threshold.
- **Opening all that waits** is still one step of the machine. CA17B studies how to split it.
- **Steps of one only.** With larger steps the factor 2 grows.
- **Finite trees, left first, the runtime's list of decisions.** The bushy tree and the chain are written by hand.

## 10. Recommendation

1. **Keep the change as an option for clients that must bound the number of subtrees**, and can build the query again from a small seed. Don't make it a default. The ordinary keeping search is faster on chains and on the generated queries, and smaller on the triangle.
2. **If it is offered, ask for a seed and a builder**, not for a tree. An interface that takes the tree gives the cost without the saving.
3. **Don't move the change into a round** without a new proof. Section 2 shows both ways in which it fails.
4. **Before any adoption**, time a tree that spreads out and then stays wide.

No decision of Tim's is needed for this step to land.

## 11. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca17c/run.py check'`, and `measure 7 raw.csv`, `memory`, `fault`. Each takes at most two minutes.
- `agda/caf2/run.sh roots $(cat agda/ca17c/roots.txt)`: exit 0.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit: all eight parts passed. This step's files are in the part `studies1`.
