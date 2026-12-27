# Report: step CA24J (free blocks count exactly)

26 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA24.md` (PR 866), CA24J · Trace [`doc/trace/CA24J.md`](../trace/CA24J.md) · Base `01be3ec` · Sources [`agda/clients/CA24J/`](../../agda/clients/CA24J), [`agda/test/refused/CA24J/`](../../agda/test/refused/CA24J)

## 1. Answer

**Yes. A stopped block whose guards restrict nothing is recognised, and all of its assignments are counted as winners at once, however little of it is paid.** An unrestricted block of five keys with three units paid has eight ways through its paid draws. It is one item of CA20D's account and counts exactly 32 (`paid-prefixes`).

**A block is recognised exactly if every row that fits its decisions and repeated keys passes the guards** (`free-sound`, `free-complete`). Then all its remaining assignments win (`free-wins`). The other way needs one hypothesis: the caller's request names the block's open keys (`wins-free`, and `unnamed` without it).

**With the other items the bounds are sound, and they never widen with more fuel** (`sound`, `refines`). Where they meet, they are the final number, also at a cut (`known`).

The account and its status are CA20D's own and aren't touched. All of it is in the verified core. Nothing was compiled or timed.

## 2. How it works

For each guard the store gets one question: is there a fitting row for which the opposite guard holds? No row for any guard means that the block is free. A block that isn't free gets CA22I's question, whether any row passes.

| Waiting item | At least | At most |
| --- | ---: | ---: |
| **Block, no row can fail** | **W** | **W** |
| Block, no row can pass | 0 | 0 |
| Any other block | 0 | W |
| Stopped split | 0 | W |

W is the number of assignments that agree with the item's decisions, 2 to the number of requested keys that are still open. A finished block adds the winners among its ends. So a block with g guards gets at most g + 1 questions, whatever is paid. This is read off the program and isn't proved.

| Module | Content |
| --- | --- |
| `Count` | The part that runs: `free`, `verdict`, `interval`. No proof |
| `Rows` | The final number: a sum at an open split, all or nothing for a block |
| `Exact` | The theorems of section 3 |
| `Controls` | Closed cases, all small blocks, and wrong accounts |

Landed definitions used: CA20D's account, CA22I's `final` (no fuel in it), its interval for finished blocks and its question, CA19B's `solved`.

## 3. What is proved

For every number of positions and keys, all guards of the language, and any earlier decisions. No request is needed:

| Statement | Name |
| --- | --- |
| `free` answers yes exactly if every fitting row passes | `free-sound`, `free-complete` |
| The opposite guard holds exactly where the guard fails | `is-opposite` |

For a block with any request:

| Statement | Name |
| --- | --- |
| **A free block's final number is W** | `free-wins` |
| If its final number is W and the request names its open keys, the block is free | `wins-free` |

For every plan, fuel and earlier decisions, if the request covers the plan (CA20C):

| Statement | Name |
| --- | --- |
| **The final number is between the bounds** | `sound` |
| **The bounds at f + g units are inside those at f units** | `refines` |
| If the two bounds are equal, they are the final number | `known` |
| They are equal if every waiting item is free or impossible, and at an exhausted search | `closed`, `exhausted-closed` |

The bounds for the waiting items also lie inside those that ask nothing, which are 0 and W for each item (`sharper`).

## 4. Controls

Keys x, y, z, all three requested, no unit paid unless stated.

| Case | Bounds | Final | Name |
| --- | --- | ---: | --- |
| Five open keys, no guard, three units paid | 32 to 32 | 32 | `paid-prefixes` |
| Word x, x: equal | 8 to 8 | 8 | `repeated` |
| Word x, y: equal | 0 to 8 | 4 | `repeated` |
| Word x, x: different | 0 to 0 | 0 | `repeated` |
| `x is true`, x was decided true | 4 to 4 | 4 | `preset` |
| `x is true`, x was decided false (conflict) | 0 to 0 | 0 | `preset` |
| `x is true`, x is open | 0 to 8 | 4 | `preset` |
| A split with two free sides, stopped | 0 to 8 | 8 | `stopped-split` |
| The same with one unit | 8 to 8 | 8 | `stopped-split` |
| Free, impossible, open and finished blocks, at 0, 1, 2, 3 units | 0–8, 0–8, 4–6, 5–5 | 5 | `mixture-bounds` |

**All small blocks.** For 1,057 lists of at most two guards over two positions, two words of keys and three sorts of decisions (6,342 blocks), the verdict agrees with a test of every row (`all-small`).

| Wrong account | Smallest case | Shown by |
| --- | --- | --- |
| **If one row passes, all do** | `x is true` | `not-feasible-wins`, `FeasibleAsFree` refused |
| The question can leave out earlier decisions | `x is true` after x = true | `not-forgetful`, `DecisionForgotten` refused |
| Bounds that meet mean a complete search | Word x, x: equal | `not-settles-status`, `ClosedAsDone` refused |
| A stopped split with free sides is free | `both-free` | `SplitLookedInto` refused |
| The block's keys needn't be requested for `wins-free` | One key y, request x | `unnamed` |
| The request needn't cover the plan | `beside`: 4 to 4, but 2 is right | `uncovered` |

Four refused files, each with an accepted twin. I also put six faults into copies of `Count`: a guard that is its own opposite, earlier decisions left out, only the first guard asked, a passing row taken as enough, impossible blocks counted as free, and finished blocks not counted. Agda refuses the proofs for each.

## 5. Limits

- **A stopped split stays at 0 to W**, also if both sides are free. Asking there means walking into the plan without fuel.
- Finished blocks are counted along the ends that the search has reached, so not faster than the search. Step CA23F (PR 880, not landed) counts them from the store. Nothing of it is used here, and the few lemmas on numbers are stated again.
- A block that is neither free nor impossible has final numbers from 1 to W - 1 for a request that names its keys. The bounds stay at 0 to W, which is weaker and needs no such hypothesis.
- **A follow-up:** the store's number of free classes could give the exact number of rows of every block, not only of the free ones. Then only stopped splits would stay open.

**Recommendation:** use the verdict where a caller shows progress of a bounded search. Nothing is proposed for the shared code.

## 6. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=01be3ec847ba15075c2f918e327ed5881e20bc81 agda/scripts/check.sh` | Passed, all eight parts, in about 50 minutes beside other whole checks. The four refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca24j/roots.txt)` | Passed. The four modules reach only the core's builtins |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Trusted: that Agda and its flags. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4, by reduction inside Agda. **Measured:** nothing.
