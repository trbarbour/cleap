# Step M224: the stages of a refusal, fixed before the counted runs

Base: main ab819a02. **now** and **again** are `#logic_neg_confirm`, the same command twice, so their difference is scatter. **quick** is the private `#m224_confirm`: the same command, where the reason of a rejection is worked out from data by a compiled program (`M224Reason.quickReason`) and not by reduction in `Meta`.

**Processes.** Every observation of a way is from its own process. In a round each way has one process, which takes all cases in an order that turns with the round. The order of the ways turns too, and is reversed in odd rounds. Lean's ordinary limits hold for every command.

**Cases.** Evidence that is right, or has one constant raised by one in the first, the middle or the last line, on one line of text (`one`) or with a line of text for each line of evidence (`lines`).

**Two measurements of each case in each process**, in turns: `whole`, from the text to the words without a clock inside, and the same with a clock between the **stages**:

| Stage | What |
| --- | --- |
| syntax | the text is parsed |
| request | the query, table and input are read |
| evidence | the evidence is elaborated |
| check | the kernel's first check |
| reason | why it is refused |
| words | the reason as a text |
| theorem_ | right evidence only: statement, theorem and message |
| end | what is left of the command: its message is kept, and its memory is freed |
| display | the messages as text |

## Runs

| Part | Requests | Counted rounds | Role |
| --- | --- | ---: | --- |
| exams | M215's ten exams, both layouts | 8, and round 0 | the main question |
| days | 300 days, each layout in half of the rounds | 8 | the largest |
| held | bakery-100, exams-12, dense-56-40, dense-90-95, fill-60-14, `one` | 4, and round 0 | **held out**: only exams-7, exams-10 and bakery-300 were timed before this was written |
| editor | ten exams, both layouts, in Lean's server, a new server for each way and round | 6, and round 0 | the wait after an edit |
| pieces | ten exams without limits: today's reason and the quick one taken apart | 3 | explanation only |

Rounds 0 are recorded and named where they lose, but not in the medians.

## Claims

1. **The stages are the whole.** For each case of `exams` and `days`, the median over rounds of (sum of stages less `whole`, same process) is at most 5% of `whole`, or at most 100 ms.
2. **The reason is the largest stage** of today's refusal of ten exams where the middle or last line is wrong, and more than half of the whole.
3. **quick refuses sooner** there: over 100 ms in the median of the paired differences, and in at least seven of eight rounds. The paired difference of a round is quick less the mean of now and again.
4. **quick costs no case over 100 ms**: a loss is a median of the paired differences over 100 ms with at least 7/8 of the rounds slower. A median over 100 ms without that stays open. Each median over 100 ms is named, in the control too, and each single round over 100 ms is counted.
5. **The words are the same** wherever today's command gives a reason, in every process. Where it says that the reason can't be read, or that the check stopped, and quick says more, that is listed as a difference and not as a success.
6. **The reason is the command's own.** `same` runs both without limits on five requests with every fault, and there quick isn't allowed to fall back. `stops` runs step M139A's 37 requests, where the kernel stops at a limit: no answer may differ.

The median of differences needn't be the difference of medians. Only the first decides here.

Budget: two and a half hours. A process that fails ends the run, and is reported. Whether the public command changes is Tim's decision, whatever comes out.

## Added after the counted runs

- `right` and `long`: 16 more rounds of ten exams with right evidence, and 12 of 300 days with right evidence and with a wrong first line. The counted rounds left these open or called them slower, though right evidence runs the same code in both commands. The results above aren't replaced.
- `stops` once more, in a new folder, for its times.
- `tables.py` required words from every way. Today's command has none where it can't read the reason.
- **Since step M224A** the public command is what `quick` was. So `now` and `again` run `#m224_before`, and `quick` runs `#logic_neg_confirm`. The data in `data` is from before that. `M224Reason.quickReason` is now `M19Confirm.rejectedReason`.
