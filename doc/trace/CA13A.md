# Step CA13A: answers that end with their status (24 December)

Source: `doc/TASK-AGDA-PARALLEL-502.md`, CA13A and its common acceptance; `doc/REVIEW-AGDA-DURING-502.md`, section 3. Report `doc/reports/REPORT-CA13A.md`. Base `fc304421` (#500), kept fixed.

## Predictions, committed before any clock was read

I had seen one set of figures for live memory on the full tree, while trying the driver out. So these are about time, and about the other trees.

1. **Checksum, then status:** both streams stay below 0.1 MB alive on every tree, whatever its size. The strict join holds all answers. The waiting join holds more than the strict one on trees that branch, and little on the chain to the right.
2. **In time** the walked stream is the fastest of the four for this demand on the bushy trees, since the collector has nothing to move. Its gain over the strict join is above 30%.
3. **First answer:** both streams are as fast as the waiting join, 4 to 5 ms with the start of the program.
4. **Status alone after a cheap cut on the left:** the waiting join takes about 5 ms, and the streams enter all 262,179 nodes and take ten times that.
5. **The chain to the left:** appending handles about n²/2 = 8 million answers for n = 4,000, as `++` does in both outcomes. The walk does not, and is faster by more than 30%.
6. **Status, then checksum, of one stream** keeps the whole stream alive. This order gains nothing in kind, only a constant.
