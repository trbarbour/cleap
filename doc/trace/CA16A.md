# Step CA16A: what compressed paths cost while right sides wait (25 December)

Source: `doc/TASK-AGDA-AFTER-559.md`, CA16A and its common acceptance; `doc/REVIEW-AGDA-AFTER-559.md`. Report `doc/reports/REPORT-CA16A.md`. Base `207bcf8f` (main after #604), and not the brief's `699aec04`: the report says why.

## Predictions, committed before any clock was read

I had seen peak live memory of the list and of compressed paths on two handwritten chains to the left, in a trial, and a census of `climb`. So these are about time, and about the other trees and stores.

1. **`climb`, plain trie:** it holds more than compressed paths, since a name of 2d + 1 bits has that many nodes. About four times as many nodes.
2. **`climb`, time:** compressed paths lose to the list at 2,000 choices, for the first answer and for all of them. Most of the difference is the collector's, which moves what waits.
3. **`climb`'s tree with short names:** compressed paths need less time than the list, and at most three times its memory.
4. **`upTo` and `triangle`:** no such cost. Few right sides wait there, and compressed paths stay the fastest store.
5. **The stream, the strict and the waiting search** hold the same nodes of the store on `climb`. The waiting search holds its lists of answers besides, if all answers are read before the status.

## How they came out

1. **Half right.** The plain trie holds more, but about twice as many nodes and not four times: a state after d decisions has 2d − 1 bits of name, against d nodes. In bytes it is 1.6 times, since its nodes are smaller.
2. **Wrong.** At 2,000 choices the list needs 13.8 seconds and compressed paths 0.37. The list compares long names that agree almost to the end. It is true that most of the time with compressed paths is the collector's.
3. **Right for the time** (7 against 62 ms). The memory is 3.3 times the list's, a little above the bound.
4. **Right for the memory. Not shown for the time:** compressed paths and the plain trie have overlapping ranges on both programs. Both are far ahead of the list.
5. **Right for the nodes.** The waiting search holds its answers later, when most states are gone. So its peak is no higher.

Not predicted: the strict search with the list is quadratic on `climb` too (report, section 6). I added the tree `g` to find the cause, after the predictions and after the first memory runs, and started the timing again with that program.

## Requirements

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| The walk agrees at any tree, fuel, related decisions, status and continuation | `CA11J.StreamsCertified.Agree.same`, instantiated as `Controls.related-walk` | The core's mode |
| Equal yields, status, prefix and fold | `CA11J.StreamsCertified` (PR 586) | The core's mode |
| The executable consumer doesn't decode the stream | `CA13A.Demands.from-stream` | `waiting.py` refuses a build that contains a proof module |
| A cut to the left of a success | `cut-left` | `refl` |
| An incoming cut | `cut-from-before` | `refl` |
| A continuation that yields a sentinel | `goes-on` | `refl` |
| A decided key at zero fuel | `no-fuel` | `refl` |
| A split inside a common prefix | `split` | `refl` |
| Conflicting decisions of siblings | `apart-from-each-other` | `refl` |
| Exactly k answers can leave the end unseen | `end-unseen` | `refl` |
| A mutant that skips the right side after a cut on the left | `Skipping`: `unnoticed`, `lost` | `SkippedRight` refused |
| Visited nodes, or a structural argument | Report, section 4 | Read off `Agree.same` |
| Space only with compiled evidence, on left chains and `triangle` | `waiting.py memory`, `census` | Output compared with an account that doesn't search |
| The cost of the waiting sides | `Cost.all-new`, `climb-holds` | The core's mode; the census |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `agda/clients/CA16A/{Programs,Cost,Controls}` | Verified core | None |
| `agda/clients/CA16A/Demands` | Executable support | `Agda.Builtin.Strict`, through `CA13A.Demands` |
| `agda/ca16a/Main.agda` | Driver, outside the study's check | One postulate, for input and output |
| `agda/test/refused/CA16A/SkippedRight` | Refused | None |

All are `--safe --cubical-compatible`, except the driver, which can't be safe.

## Decisions, and what was rejected

**No walk of its own.** PR 586 has it for any store. The brief was written before that.

**A generated program shows the cost, not a handwritten tree.** `climb` goes through the generator and its certificate, so names of this kind really occur.

**The theorem counts nodes with the store's own size function** (`CA11C.Size.nodes`). The nodes that an update makes are counted by `Cost.makes`, which follows `put` case by case. CA11C's own count has the same numbers, but it belongs to executable support, and the audit gate refuses it in a core proof.

**The census has an upper bound without tolerance** and a lower one of 95%, since a timer can miss the peak and can't exceed it.

**No list on the waiting sides.** It needs a walk with two states, or a trie rebuilt at each right side.

## Left open

A store with balanced maps. The hybrid search with compressed paths. A theorem that counts steps.
