# Step CA16A: what compressed paths cost while right sides wait (25 December)

Source: `doc/TASK-AGDA-AFTER-559.md`, CA16A and its common acceptance; `doc/REVIEW-AGDA-AFTER-559.md`. Report `doc/reports/REPORT-CA16A.md`. Base `207bcf8f` (main after #604), and not the brief's `699aec04`: the report says why.

## Predictions, committed before any clock was read

I had seen peak live memory of the list and of compressed paths on two handwritten chains to the left, in a trial, and a census of `climb`. So these are about time, and about the other trees and stores.

1. **`climb`, plain trie:** it holds more than compressed paths, since a name of 2d + 1 bits has that many nodes. About four times as many nodes.
2. **`climb`, time:** compressed paths lose to the list at 2,000 choices, for the first answer and for all of them. Most of the difference is the collector's, which moves what waits.
3. **`climb`'s tree with short names:** compressed paths need less time than the list, and at most three times its memory.
4. **`upTo` and `triangle`:** no such cost. Few right sides wait there, and compressed paths stay the fastest store.
5. **The stream, the strict and the waiting search** hold the same nodes of the store on `climb`. The waiting search holds its lists of answers besides, if all answers are read before the status.
