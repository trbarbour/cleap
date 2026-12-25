# Report: step CA17F (does a compiled client make the search of one request more than once?)

25 December 2026 · Claude for Timothy Barbour · Brief [CA17F](../TASK-AGDA-ROUNDS.md#ca17f) · Trace [`doc/trace/CA17F.md`](../trace/CA17F.md) · Started from `8aa4ec4`, submitted on `7c782ab` · Sources [`agda/clients/CA17F/`](../../agda/clients/CA17F), [`agda/test/refused/CA17F/`](../../agda/test/refused/CA17F), [`agda/ca17f/`](../../agda/ca17f)

## 1. Answer

**Yes, up to three times, and every result stays right.** Making the request opaque, as PR 582 did, cures clients that match on the result. It doesn't cure clients that name the result with `let` or `where` and then use both parts. Those can still search twice.

**One check caught every repetition: count the transitions of a client that uses both parts, in a profiling build at `-O0`, and compare with the exact number.** The proofs, the results and the number of tree nodes forced can't see a repetition. The count at `-O`, which PR 582's guard uses, misses some that GHC happens to remove.

**No limit on bytes for each transition can do it.** One correct search of the triangle costs 878 bytes for each transition. Searching twice in another workload costs 636.

**The landed compiled clients of `CA11J.Rounds` don't have the fault.** All of them match on `more` or pass its result on, which is safe, and a comment there already warns of names in a `where`. The one that repeats does so on purpose. But CA14G's `requests`, a function from the proofs, does have it: compiled, it searches three times for each request but the last. No landed program compiles it.

## 2. What was compared

A request asks CA14G's kept search for k answers within q transitions. It returns the answers (`got`) and the search that is left (`rest`). There are six forms of it in `Requests`:

| Form | What it is |
| --- | --- |
| `plain` | A transparent function that returns a record |
| `fixed` | The same with a record without eta |
| `boxed` | The same with a `data` type, so without fields |
| `sealed` | `plain`, but opaque. This is PR 582's cure |
| `handed` | Opaque, and it returns nothing to name: the client gives it a function of both parts |
| `twice` | Wrong on purpose: opaque, with a search for each part |

Clients take the result apart in five ways, and use the answers, the rest, both or nothing. That makes 66 clients. A client that passes the result to a function, `named`, is the control that shares.

**The contract, for every k, every q and every search**, in `Same`: each form returns what CA14G's `requests` returns for one request (`first-is`, `sealed-is`, `handed-is` and so on), and each client reports the same as the sharing control with the same part. So all of CA14G.Demand's theorems hold of these requests. Every one of these proofs is `refl`, and `twice` has them too. **That is the point: definitional equality says nothing about how often a value is computed.**

## 3. How often the search is made

"As written" is the build at `-O0`. "Optimised" is Agda's usual `-O`, counted with GHC's ticky counters. One search of the first request makes 1,021 transitions; all other requests gave the same multiples.

| The client | Uses | As written | Optimised |
| --- | --- | --- | --- |
| matches on `plain`, `fixed` or `boxed` | answers / rest / both / nothing | 1 / 2 / 3 / 0 | 1 / 2 / 3 / 0 |
| matches on `sealed`; gives `handed` a function; passes any of `plain`, `fixed`, `sealed` to a function | any, also nothing | 1 | 1 |
| names it in `let` or `where`, uses one part | answers / rest | 1 | 1 |
| the same, both parts go to one function | both | **2** | 1: GHC merges them |
| the same, each part goes to its own function | both | **2** | **2** |
| asks `twice` and passes the result on | answers / rest / both / nothing | 1 / 1 / 2 / 0 | 1 / 1 / 2 / 0 |

The rows with `let` and `where` hold for **every** form that they were tried with, `sealed` included. `handed` too repeats if its client makes a record again and names that.

**Smallest distinguishing case.** With `sealed` in both, these differ only in how the result is named. The first makes one search and the second two:

```agda
match-both k q s with sealed k q s
... | reply vs r = of-both vs r

apart-both k q s = let r = sealed k q s in length (got r) ∷ of-rest (rest r)
```

**Why.** There are three causes.

1. **Agda unfolds what stands in a `with`.** It goes on until it sees the constructor, and then needs no match. It copies the request into each part. An opaque request can't be unfolded, so the match stays and the search has one owner. A record without eta or a `data` type doesn't stop this.
2. **Agda replaces a `let` by its definition**, and a name in a `where` becomes a function that each use calls. Being opaque doesn't matter here: the call itself is copied.
3. **GHC merges some copies.** It does so if it finds two equal calls side by side. If each stands inside a delayed argument of its own it doesn't. Which of the two happens depends on the code around it, so a client shouldn't rely on it. In no case did GHC add work.

**What forcing the fields changes.** The copies are lazy, so only the parts that are used are paid for. The answers need one copy. The rest has three parts, what is pending, what waits and the step of the limit. These clients read the first two, so they pay twice, and the third copy is in the text and never runs. A test that reads only the answers therefore sees **one** search in the broken client. A test has to use both parts, and all of the rest that a real client uses.

**Several requests, one after the other.** `listed` has the text of `CA14G.Demand.requests`, with names in a `where`. `passed` hands each result to a function, as `CA11J.Rounds.serve` does. Both are proved equal to `requests` for every list of requests (`Same.listed-is`, `passed-is`). For 8 requests of 20 transitions `passed` makes 160 and `listed` 460, in both builds. For m requests that is 3m − 1 searches instead of m. It doesn't grow faster, because the state that goes on to the next request is computed once and then shared.

## 4. Which check notices it

| Check | Notices | Misses |
| --- | --- | --- |
| The proofs in `Same`; printed results | nothing | every repetition |
| Tree nodes forced, with a bell in each node | nothing | every repetition. A second search walks the same tree, whose nodes were already computed, so the count stays at 1,021 |
| Bytes for each transition | large repetitions on a workload whose cost is known | see below |
| `advance` entered, profiled at `-O` (PR 582's guard) | those that remain in that build | `let` with both parts in one function. It also reports two for `where`, where the usual build makes one search |
| `advance` entered, ticky counters at `-O` | exactly the work of the program that is delivered | copies that GHC removed this time |
| **`advance` entered, profiled at `-O0`** | **every one of the 66 clients, exactly** | requests that weren't run |
| How often the search stands in the emitted text | every one, before anything is compiled by GHC | It can only warn: it counts copies that never run. And it can't see a repetition by recursion or by a function that is called twice |

**Bytes.** Each number is for each transition of one search, with the cost of starting the program taken off.

| Request | One search | Two |
| --- | --- | --- |
| Triangle 96, every answer | **878** | 1,156 |
| Triangle 40, every answer | 640 | 917 |
| 1,024 answers of one price | 421 | 712 |
| A chain of 200, limit raised in steps of one | 442 | 797 |
| The first answer beside failing trees of height 12 | 364 | **636** |

PR 582's limit of 600 is sound as an alarm on its one workload. Used on others it would reject the correct triangle, and a limit that lets the triangle pass accepts a double search elsewhere. A repeated request that is small beside the rest of a session would disappear in any average.

**Requests used for the counts:** an answer after 1,021 transitions among failing trees; a cheap answer beside trees of 2^40 leaves; nine answers of the generated triangle; a stop exactly at the boundary of a round, and one transition later; and no work at all, once by quota and once by answers. For the last two the expected count is 0 and is compared as a number, so nothing is divided by zero. They can't show a repetition, since two times nothing is nothing.

**Three deliberate faults**, none of which changes a result or the nodes forced: `sealed` made transparent (3,063 instead of 1,021), `handed` with a search for each part (2,042), and a client of `handed` that asks again (2,042). The count at `-O0` notices all three. For the last two the proofs were run as well, and still hold. For the last one the optimised build shows 1,021.

## 5. Recommendation

1. **The smallest robust check:** for each function that returns a search result as a record, one client that uses both parts, one request with some hundred transitions, a build with `-O0 -prof -fprof-auto-top`, and **equality** with a number from an independent account. No byte limit and no timing are needed. For PR 582's guard this means adding `--ghc-flag=-O0`. That is its owner's choice.
2. **A rule for clients**, since no form protects them all: take a result apart by a match on an opaque request, or pass it to a function. Don't name it in `let` or `where` and then take both fields.
3. **Don't compile `CA14G.Demand.requests`.** It is good as a specification. Programs should use `CA11J.Rounds.serve`. A sentence in its comment would do, and is left to its owner.
4. **For a new interface, consider `handed`'s shape**, where the client gives a function of both parts. There is nothing to name, so the easy way is the right way. It costs a less direct style.
5. **Keep requests opaque.** It is needed for `with`, which most clients use.
6. No change to shared code follows from this study.

## 6. Limits

- The counts are evidence about these 66 clients with the pinned Agda 2.8 and GHC 9.12.4. There is no theorem about cost. Another version can copy or merge differently, and `run.py check` compares every number exactly so that this would show.
- Sessions were measured with one kind of request, within one round.
- `rounds` in `agda/ca14b/Main.agda` also writes a step twice. It belongs to another study and to another machine, and wasn't measured.
- Only the `advance` of CA14G's `Keep` is counted. A repeated conversion of the answers, which is short, would not be noticed.
- Clients written with a request as a parameter of a module weren't tried, since Agda can't unfold a parameter.
- That GHC adds no work was seen in every case and is not proved.

## 7. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca17f/run.py check <directory>'`: 66 clients on 7 requests in 4 builds, the sessions and the bytes, about 80 seconds. It writes the three files in [`agda/ca17f/recorded/`](../../agda/ca17f/recorded).
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca17f/run.py fault'`: the three faults, 3 minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca17f/roots.txt)`. The inventory: `python3 agda/caf3/gate.py inventory --base 7c782ab`.
- The study's whole check: `CLEAP_AGDA_BASE=8aa4ec432e3293efcbafcf96b9b49d281f0ff539 agda/scripts/check.sh`. All eight parts passed on this base, each run by itself.
