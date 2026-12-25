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

## How they came out

2 to 6 as predicted. **1 was wrong in two ways.** On chains the streams grow with the depth (0.38 MB at 4,000), since the decisions of the path are alive. And I had said nothing about the chain to the left, where the waiting join holds n²/2 list cells.

## Requirements

| Requirement | Met by | Verified by |
| --- | --- | --- |
| One occurrence and a tail, or a terminal status | `Stream` | Core |
| A cut on the left admits all right answers and reaches the final status | `append`, `spoil`; in `walk` the carried status | `append-decodes`; `refused/CA13A/CutEndsStream`, `CutForgotten` |
| Landed Runtime and CA10C as controls | `Demands`, engines `r` and `p` | `stream.py check` |
| An explicit strict reference, frozen locally | `Strict` | `strict-same`; emitted code in `stream.py check` |
| Decoding agrees with `search` for every tree, state and fuel | `Agreement` | Core |
| A fold with the same summary and status, and no decoded list | `fold`, `fold-same` | Core; flat memory in `memory.txt` |
| Cut then success, repeated keys, duplicates, empty lists, early stop | `Controls` | Core; `refused/CA13A/StatusAfterStopping` |
| The cost of the status first, made explicit | `Work.status-enters-all`, `apart` | Core; `refused/CA13A/StatusSkipsRight`; counts |
| First answer, checksum then status, status first, on full trees and long chains | `Demands`, `Trees` | `stream.py measure` |
| Maximum residency, of the program and not of the script that starts it | CA11I's `launch.c`, used as it landed; `run` refuses a figure that could be the launcher's | `stream.py measure` |
| Equal demand on all variants | One checksum step, forced in the same way for lists and streams | `stream.py check`: nodes before and after the first output |
| Residual closures | GHC's census | `census.txt` |
| A recommendation only if the results justify it | Report, sections 1 and 7 | |
| No change to the join or to a comparator | No shared file is touched | The diff |

## Decisions, and what was rejected

**The status is a constructor's field and not an index.** A type that says `cut` or `exhausted` would need the status before the answers, which is the retention under study.

**The walk carries the left status and not a flag to be combined at the end.** It is always a finished value, so nothing waits. The appended stream is kept because it is the obvious definition, the one that the proof goes through, and a control for the cost of moving answers.

**`take` returns `Maybe Status`.** A client that stops can't know the status, and `cut` would be a false report.

**The checksum is forced in the support module, for lists and streams alike.** Without that, the fold's sums pile up and hide what the stream does. The searches and the streams force nothing.

**The status could also be sent along with each answer.** It would tell a client of an early cut, but only at the next answer, and it would cost a field in each. Not built.

## Left open

The walk with the compressed store. Whether the joint review still wants the runtime's `join` to wait.
